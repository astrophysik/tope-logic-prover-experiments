module Prover.Z3 (z3Prover) where

import Control.Exception (bracket_, handle)
import Control.Monad ((>=>))
import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.IO.Class (liftIO)
import Control.Monad.Trans.Class (lift)
import Corpus (SequentCase (..))
import qualified Data.Map.Strict as Map
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import G4ipProver.CubeTerm (normalise)
import G4ipProver.Proposition (Atom (..), CubeType (..), Prop (..), Term (..))
import G4ipProver.TopeParser (TypeEnv, parseCubeContext, parseTopeProp)
import Prover.Interface (Prover (..), ProverResult (..))
import qualified Z3.Monad as Z3


z3Prover :: Int -> IO Prover
z3Prover limit = do
  env <- Z3.newEnv (Just Z3.QF_IDL) Z3.stdOpts
  Z3.evalZ3WithEnv (Z3.push >> Z3.pop 1) env
  pure (Prover "z3" (proveWithZ3 env limit))

proveWithZ3 :: Z3.Z3Env -> Int -> SequentCase -> IO ProverResult
proveWithZ3 env limit sequent
  | source sequent /= "topes" = pure (ProverUnsupported "Z3 supports only positive tope sequents")
  | otherwise = do
      start <- getMonotonicTimeNSec
      case parseSequent sequent of
        Left err -> pure (ProverUnsupported err)
        Right (types, premises, conclusion) ->
          handle onError $
            bracket_ (run Z3.push) (run (Z3.pop 1)) $
              run (solve start limit types premises conclusion)
  where
    run action = Z3.evalZ3WithEnv action env
    onError :: Z3.Z3Error -> IO ProverResult
    onError = pure . ProverError . show

parseSequent :: SequentCase -> Either String (TypeEnv, [Prop], Prop)
parseSequent sequent = do
  types <- parseCubeContext (context sequent)
  premises <- traverse (parseTopeProp types) (hypotheses sequent)
  conclusion <- parseTopeProp types (goal sequent)
  pure (types, premises, conclusion)

type Ranks = Map.Map Term Z3.AST

encodeContext :: TypeEnv -> Z3.Z3 Ranks
encodeContext types = do
  let terms = concatMap (\(name, ty) -> coordinates ty (Var name)) types
      n = length terms
  zero <- Z3.mkIntNum (0 :: Int)
  one <- Z3.mkIntNum (n + 1)
  let rank i = do
        x <- Z3.mkIntVar =<< Z3.mkIntSymbol i
        Z3.assert =<< Z3.mkLe zero x
        Z3.assert =<< Z3.mkLe x one
        pure x
  vars <- traverse rank [0 .. n - 1]
  pure $ Map.fromList ((ZeroTerm, zero) : (OneTerm, one) : zip terms vars)
  where
    coordinates Unit _ = []
    coordinates Interval t = [t]
    coordinates (Product a b) t = coordinates a (Fst t) ++ coordinates b (Snd t)

checkWithin :: Word64 -> Int -> Z3.Z3 Z3.Result
checkWithin start limit = do
  now <- liftIO getMonotonicTimeNSec
  let remaining = limit - fromIntegral ((now - start) `div` 1000000)
  if remaining <= 0
    then pure Z3.Undef
    else do
      params <- Z3.mkParams
      key <- Z3.mkStringSymbol "timeout"
      Z3.paramsSetUInt params key (fromIntegral remaining)
      Z3.solverSetParams params
      Z3.check

solve :: Word64 -> Int -> TypeEnv -> [Prop] -> Prop -> Z3.Z3 ProverResult
solve start limit types premises conclusion = do
  ranks <- encodeContext types
  result <- runExceptT $ do
    mapM_ (encode ranks >=> lift . Z3.assert) premises
    goalAst <- encode ranks conclusion
    lift $ Z3.assert =<< Z3.mkNot goalAst
    lift (checkWithin start limit)
  pure $ case result of
    Left err -> ProverUnsupported err
    Right Z3.Unsat -> ProverDerivable
    Right Z3.Sat -> ProverUnderivable
    Right Z3.Undef -> ProverUnknown

encode :: Ranks -> Prop -> ExceptT String Z3.Z3 Z3.AST
encode ranks = formula
  where
    formula T = lift Z3.mkTrue
    formula F = lift Z3.mkFalse
    formula (Atom name) = lift $ Z3.mkBoolVar =<< Z3.mkStringSymbol name
    formula (And p q) = binary Z3.mkAnd (formula p) (formula q)
    formula (Or p q) = binary Z3.mkOr (formula p) (formula q)
    formula (LessAtom (Less x y)) = relation Z3.mkLe x y
    formula (EqAtom (Equality ty x y)) = equal ty x y
    formula _ = throwError "Expected a positive tope formula"

    equal Unit _ _ = lift Z3.mkTrue
    equal Interval x y = relation Z3.mkEq x y
    equal (Product a b) x y =
      binary Z3.mkAnd (equal a (Fst x) (Fst y)) (equal b (Snd x) (Snd y))

    binary op p q = sequence [p, q] >>= lift . op
    relation op x y = do
      a <- rank x
      b <- rank y
      lift (op a b)
    rank :: Term -> ExceptT String Z3.Z3 Z3.AST
    rank t = case Map.lookup (normalise t) ranks of
      Just x -> pure x
      Nothing -> throwError ("Unknown coordinate " ++ show t)
