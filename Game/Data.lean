/-import Mathlib.Data.Analysis.Filter
import Mathlib.Data.Analysis.Topology
import Mathlib.Data.Array.Basic
import Mathlib.Data.Array.Defs
import Mathlib.Data.Array.Lemmas
import Mathlib.Data.BinaryHeap
import Mathlib.Data.BitVec.Defs
import Mathlib.Data.BitVec.Lemmas
import Mathlib.Data.Bool.AllAny
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Bool.Count
import Mathlib.Data.Bool.Set
import Mathlib.Data.Bracket
import Mathlib.Data.Buffer.Basic
import Mathlib.Data.Buffer.Parser.Basic
import Mathlib.Data.Buffer.Parser.Numeral
import Mathlib.Data.Bundle
import Mathlib.Data.ByteArray
import Mathlib.Data.Char
import Mathlib.Data.Complex.Abs
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Complex.Cardinality
import Mathlib.Data.Complex.Determinant
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Complex.Module
import Mathlib.Data.Complex.Order
import Mathlib.Data.Complex.Orientation
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Countable.Small
import Mathlib.Data.DFinsupp.Basic
import Mathlib.Data.DFinsupp.Encodable
import Mathlib.Data.DFinsupp.Interval
import Mathlib.Data.DFinsupp.Lex
import Mathlib.Data.DFinsupp.Multiset
import Mathlib.Data.DFinsupp.NeLocus
import Mathlib.Data.DFinsupp.Order
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.DList.Basic
import Mathlib.Data.DList.Defs
import Mathlib.Data.DList.Instances
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Equiv.Functor
import Mathlib.Data.Erased
import Mathlib.Data.FP.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Fin2
import Mathlib.Data.Fin.FlagRange
import Mathlib.Data.Fin.Interval
import Mathlib.Data.Fin.OrderHom
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.BubbleSortInduction
import Mathlib.Data.Fin.Tuple.Curry
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fin.Tuple.Monotone
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FinEnum-/
-- import Mathlib.Data.Finite.Basic
-- import Mathlib.Data.Finite.Card
-- import Mathlib.Data.Finite.Defs
-- import Mathlib.Data.Finite.Set
import Mathlib.Data.Finmap
-- import Mathlib.Data.Finset.Antidiagonal
-- import Mathlib.Data.Finset.Attr
-- import Mathlib.Data.Finset.Basic
-- import Mathlib.Data.Finset.Card
-- import Mathlib.Data.Finset.Fin
-- import Mathlib.Data.Finset.Finsupp
-- import Mathlib.Data.Finset.Fold
-- import Mathlib.Data.Finset.Functor
-- import Mathlib.Data.Finset.Grade
-- import Mathlib.Data.Finset.Image
-- import Mathlib.Data.Finset.Interval
-- import Mathlib.Data.Finset.Lattice
-- import Mathlib.Data.Finset.LocallyFinite.Basic
-- import Mathlib.Data.Finset.LocallyFinite.Box
-- import Mathlib.Data.Finset.MulAntidiagonal
-- import Mathlib.Data.Finset.NAry
-- import Mathlib.Data.Finset.NatAntidiagonal
-- import Mathlib.Data.Finset.NatDivisors
-- import Mathlib.Data.Finset.NoncommProd
-- import Mathlib.Data.Finset.Option
-- import Mathlib.Data.Finset.Order
-- import Mathlib.Data.Finset.PImage
-- import Mathlib.Data.Finset.Pairwise
-- import Mathlib.Data.Finset.Pi
-- import Mathlib.Data.Finset.PiAntidiagonal
-- import Mathlib.Data.Finset.PiInduction
-- import Mathlib.Data.Finset.Piecewise
-- import Mathlib.Data.Finset.Pointwise
-- import Mathlib.Data.Finset.Pointwise.Interval
-- import Mathlib.Data.Finset.Powerset
-- import Mathlib.Data.Finset.Preimage
-- import Mathlib.Data.Finset.Prod
-- import Mathlib.Data.Finset.Sigma
-- import Mathlib.Data.Finset.Slice
-- import Mathlib.Data.Finset.Sort
-- import Mathlib.Data.Finset.Sum
-- import Mathlib.Data.Finset.Sups
-- import Mathlib.Data.Finset.Sym
-- import Mathlib.Data.Finset.Union
-- import Mathlib.Data.Finset.Update
/-import Mathlib.Data.Finsupp.AList
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Lex
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.NeLocus
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Fintype.Array
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Parity
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Units
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Embedding
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.HashMap
import Mathlib.Data.Holor-/
-- import Mathlib.Data.Int.AbsoluteValue
-- import Mathlib.Data.Int.Associated
-- import Mathlib.Data.Int.Basic
-- import Mathlib.Data.Int.Bitwise
-- import Mathlib.Data.Int.CardIntervalMod
-- import Mathlib.Data.Int.Cast.Basic
-- import Mathlib.Data.Int.Cast.Defs
-- import Mathlib.Data.Int.Cast.Field
-- import Mathlib.Data.Int.Cast.Lemmas
-- import Mathlib.Data.Int.Cast.Prod
-- import Mathlib.Data.Int.CharZero
-- import Mathlib.Data.Int.ConditionallyCompleteOrder
-- import Mathlib.Data.Int.Defs
-- import Mathlib.Data.Int.Div
-- import Mathlib.Data.Int.Dvd.Basic
-- import Mathlib.Data.Int.Dvd.Pow
-- import Mathlib.Data.Int.GCD
-- import Mathlib.Data.Int.Interval
-- import Mathlib.Data.Int.LeastGreatest
-- import Mathlib.Data.Int.Lemmas
-- import Mathlib.Data.Int.Log
-- import Mathlib.Data.Int.ModEq
-- import Mathlib.Data.Int.NatPrime
-- import Mathlib.Data.Int.Order.Basic
-- import Mathlib.Data.Int.Order.Lemmas
-- import Mathlib.Data.Int.Order.Units
-- import Mathlib.Data.Int.Parity
-- import Mathlib.Data.Int.Range
-- import Mathlib.Data.Int.Sqrt
-- import Mathlib.Data.Int.Star
-- import Mathlib.Data.Int.SuccPred
-- import Mathlib.Data.Int.Units
/-import Mathlib.Data.LazyList.Basic
import Mathlib.Data.List.AList
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.Cycle
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Destutter
import Mathlib.Data.List.DropRight
import Mathlib.Data.List.Duplicate
import Mathlib.Data.List.EditDistance.Bounds
import Mathlib.Data.List.EditDistance.Defs
import Mathlib.Data.List.EditDistance.Estimator
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Func
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertNth
import Mathlib.Data.List.Intervals
import Mathlib.Data.List.Join
import Mathlib.Data.List.Lattice
import Mathlib.Data.List.Lemmas
import Mathlib.Data.List.Lex
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.NatAntidiagonal
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Palindrome
import Mathlib.Data.List.Perm
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Prime
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sections
import Mathlib.Data.List.Sigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sym
import Mathlib.Data.List.TFAE
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.List.Zip
import Mathlib.Data.MLList.BestFirst
import Mathlib.Data.MLList.Dedup
import Mathlib.Data.MLList.DepthFirst
import Mathlib.Data.MLList.IO
import Mathlib.Data.MLList.Split-/
import Mathlib.Data.Matrix.Auto
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.DMatrix
import Mathlib.LinearAlgebra.Matrix.DualNumber
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Invertible
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.Matrix.RowCol
/-import Mathlib.Data.Matroid.Basic
import Mathlib.Data.Matroid.Dual
import Mathlib.Data.Matroid.IndepAxioms
import Mathlib.Data.Matroid.Init-/
-- import Mathlib.Data.Multiset.Antidiagonal
-- import Mathlib.Data.Multiset.Basic
-- import Mathlib.Data.Multiset.Bind
-- import Mathlib.Data.Multiset.Dedup
-- import Mathlib.Data.Multiset.FinsetOps
-- import Mathlib.Data.Multiset.Fintype
-- import Mathlib.Data.Multiset.Fold
-- import Mathlib.Data.Multiset.Functor
-- import Mathlib.Data.Multiset.Interval
-- import Mathlib.Data.Multiset.Lattice
-- import Mathlib.Data.Multiset.LocallyFinite
-- import Mathlib.Data.Multiset.NatAntidiagonal
-- import Mathlib.Data.Multiset.Nodup
-- import Mathlib.Data.Multiset.Pi
-- import Mathlib.Data.Multiset.Powerset
-- import Mathlib.Data.Multiset.Range
-- import Mathlib.Data.Multiset.Sections
-- import Mathlib.Data.Multiset.Sort
-- import Mathlib.Data.Multiset.Sum
-- import Mathlib.Data.Multiset.Sym
/-import Mathlib.Data.MvPolynomial.Basic
import Mathlib.Data.MvPolynomial.Cardinal
import Mathlib.Data.MvPolynomial.Comap
import Mathlib.Data.MvPolynomial.CommRing
import Mathlib.Data.MvPolynomial.Counit
import Mathlib.Data.MvPolynomial.Degrees
import Mathlib.Data.MvPolynomial.Derivation
import Mathlib.Data.MvPolynomial.Division
import Mathlib.Data.MvPolynomial.Equiv
import Mathlib.Data.MvPolynomial.Expand
import Mathlib.Data.MvPolynomial.Funext
import Mathlib.Data.MvPolynomial.Invertible
import Mathlib.Data.MvPolynomial.Monad
import Mathlib.Data.MvPolynomial.PDeriv
import Mathlib.Data.MvPolynomial.Polynomial
import Mathlib.Data.MvPolynomial.Rename
import Mathlib.Data.MvPolynomial.Supported
import Mathlib.Data.MvPolynomial.Variables
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNRat.Lemmas-/
-- import Mathlib.Data.Nat.Basic
-- import Mathlib.Data.Nat.Bits
-- import Mathlib.Data.Nat.Bitwise
-- import Mathlib.Data.Nat.Cast.Basic
-- import Mathlib.Data.Nat.Cast.Commute
-- import Mathlib.Data.Nat.Cast.Defs
-- import Mathlib.Data.Nat.Cast.Field
-- import Mathlib.Data.Nat.Cast.NeZero
-- import Mathlib.Data.Nat.Cast.Order
-- import Mathlib.Data.Nat.Cast.Prod
-- import Mathlib.Data.Nat.Cast.SetInterval
-- import Mathlib.Data.Nat.Cast.Synonym
-- import Mathlib.Data.Nat.Cast.WithTop
-- import Mathlib.Data.Nat.ChineseRemainder
-- import Mathlib.Data.Nat.Choose.Basic
-- import Mathlib.Data.Nat.Choose.Bounds
-- import Mathlib.Data.Nat.Choose.Cast
-- import Mathlib.Data.Nat.Choose.Central
-- import Mathlib.Data.Nat.Choose.Dvd
-- import Mathlib.Data.Nat.Choose.Factorization
-- import Mathlib.Data.Nat.Choose.Multinomial
-- import Mathlib.Data.Nat.Choose.Sum
-- import Mathlib.Data.Nat.Choose.Vandermonde
-- import Mathlib.Data.Nat.Count
-- import Mathlib.Data.Nat.Defs
-- import Mathlib.Data.Nat.Digits
-- import Mathlib.Data.Nat.Dist
-- import Mathlib.Data.Nat.EvenOddRec
-- import Mathlib.Data.Nat.Factorial.Basic
-- import Mathlib.Data.Nat.Factorial.BigOperators
-- import Mathlib.Data.Nat.Factorial.Cast
-- import Mathlib.Data.Nat.Factorial.DoubleFactorial
-- import Mathlib.Data.Nat.Factorial.SuperFactorial
-- import Mathlib.Data.Nat.Factorization.Basic
-- import Mathlib.Data.Nat.Factorization.PrimePow
-- import Mathlib.Data.Nat.Factorization.Root
-- import Mathlib.Data.Nat.Factors
-- import Mathlib.Data.Nat.Fib.Basic
-- import Mathlib.Data.Nat.Fib.Zeckendorf
-- import Mathlib.Data.Nat.ForSqrt
-- import Mathlib.Data.Nat.GCD.Basic
-- import Mathlib.Data.Nat.GCD.BigOperators
-- import Mathlib.Data.Nat.Hyperoperation
-- import Mathlib.Data.Nat.Interval
-- import Mathlib.Data.Nat.Lattice
-- import Mathlib.Data.Nat.Log
-- import Mathlib.Data.Nat.MaxPowDiv
-- import Mathlib.Data.Nat.ModEq
-- import Mathlib.Data.Nat.Multiplicity
-- import Mathlib.Data.Nat.Nth
-- import Mathlib.Data.Nat.Order.Basic
-- import Mathlib.Data.Nat.Order.Lemmas
-- import Mathlib.Data.Nat.PSub
-- import Mathlib.Data.Nat.Pairing
-- import Mathlib.Data.Nat.Parity
-- import Mathlib.Data.Nat.PartENat
-- import Mathlib.Data.Nat.Periodic
-- import Mathlib.Data.Nat.Prime
-- import Mathlib.Data.Nat.PrimeFin
-- import Mathlib.Data.Nat.PrimeNormNum
-- import Mathlib.Data.Nat.Set
-- import Mathlib.Data.Nat.Size
-- import Mathlib.Data.Nat.Sqrt
-- import Mathlib.Data.Nat.SqrtNormNum
-- import Mathlib.Data.Nat.Squarefree
-- import Mathlib.Data.Nat.SuccPred
-- import Mathlib.Data.Nat.Totient
-- import Mathlib.Data.Nat.Units
-- import Mathlib.Data.Nat.Upto
-- import Mathlib.Data.Nat.WithBot
import Mathlib.Data.Num.Basic
import Mathlib.Data.Num.Bitwise
import Mathlib.Data.Num.Lemmas
import Mathlib.Data.Num.Prime
import Mathlib.Basic.Opposite
/-import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.Defs
import Mathlib.Data.Option.NAry
import Mathlib.Data.Ordmap.Ordnode
import Mathlib.Data.Ordmap.Ordset
import Mathlib.Data.PEquiv
import Mathlib.Data.PFun
import Mathlib.Data.PFunctor.Multivariate.Basic
import Mathlib.Data.PFunctor.Multivariate.M
import Mathlib.Data.PFunctor.Multivariate.W
import Mathlib.Data.PFunctor.Univariate.Basic
import Mathlib.Data.PFunctor.Univariate.M-/
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.Data.PNat.Factors
import Mathlib.Data.PNat.Find
import Mathlib.Data.PNat.Interval
import Mathlib.Data.PNat.Prime
import Mathlib.Data.PNat.Xgcd
/-import Mathlib.Data.PSigma.Order
import Mathlib.Data.Part
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Pi.Lex
import Mathlib.Data.Polynomial.AlgebraMap
import Mathlib.Data.Polynomial.Basic
import Mathlib.Data.Polynomial.CancelLeads
import Mathlib.Data.Polynomial.Cardinal
import Mathlib.Data.Polynomial.Coeff
import Mathlib.Data.Polynomial.Degree.CardPowDegree
import Mathlib.Data.Polynomial.Degree.Definitions
import Mathlib.Data.Polynomial.Degree.Lemmas
import Mathlib.Data.Polynomial.Degree.TrailingDegree
import Mathlib.Data.Polynomial.DenomsClearable
import Mathlib.Data.Polynomial.Derivation
import Mathlib.Data.Polynomial.Derivative
import Mathlib.Data.Polynomial.Div
import Mathlib.Data.Polynomial.EraseLead
import Mathlib.Data.Polynomial.Eval
import Mathlib.Data.Polynomial.Expand
import Mathlib.Data.Polynomial.FieldDivision
import Mathlib.Data.Polynomial.HasseDeriv
import Mathlib.Data.Polynomial.Identities
import Mathlib.Data.Polynomial.Induction
import Mathlib.Data.Polynomial.Inductions
import Mathlib.Data.Polynomial.Laurent
import Mathlib.Data.Polynomial.Lifts
import Mathlib.Data.Polynomial.Mirror
import Mathlib.Data.Polynomial.Module.Basic
import Mathlib.Data.Polynomial.Module.FiniteDimensional
import Mathlib.Data.Polynomial.Monic
import Mathlib.Data.Polynomial.Monomial
import Mathlib.Data.Polynomial.PartialFractions
import Mathlib.Data.Polynomial.Reverse
import Mathlib.Data.Polynomial.RingDivision
import Mathlib.Data.Polynomial.Smeval
import Mathlib.Data.Polynomial.SpecificDegree
import Mathlib.Data.Polynomial.Splits
import Mathlib.Data.Polynomial.Taylor
import Mathlib.Data.Polynomial.UnitTrinomial
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Prod.PProd
import Mathlib.Data.Prod.TProd
import Mathlib.Data.QPF.Multivariate.Basic
import Mathlib.Data.QPF.Multivariate.Constructions.Cofix
import Mathlib.Data.QPF.Multivariate.Constructions.Comp
import Mathlib.Data.QPF.Multivariate.Constructions.Const
import Mathlib.Data.QPF.Multivariate.Constructions.Fix
import Mathlib.Data.QPF.Multivariate.Constructions.Prj
import Mathlib.Data.QPF.Multivariate.Constructions.Quot
import Mathlib.Data.QPF.Multivariate.Constructions.Sigma
import Mathlib.Data.QPF.Univariate.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Rat.Field
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Init
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Order
import Mathlib.Data.Rat.Sqrt
import Mathlib.Data.Rat.Star
import Mathlib.Data.Rbmap.Basic
import Mathlib.Data.Rbmap.Default
import Mathlib.Data.Rbtree.Basic
import Mathlib.Data.Rbtree.DefaultLt
import Mathlib.Data.Rbtree.Find
import Mathlib.Data.Rbtree.Init
import Mathlib.Data.Rbtree.Insert
import Mathlib.Data.Rbtree.Main
import Mathlib.Data.Rbtree.MinMax-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Cardinality
/-import Mathlib.Data.Real.ConjExponents
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Data.Real.EReal
import Mathlib.Data.Real.GoldenRatio
import Mathlib.Data.Real.Hyperreal
import Mathlib.Data.Real.Irrational
import Mathlib.Data.Real.NNReal
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Real.Pi.Leibniz
import Mathlib.Data.Real.Pi.Wallis
import Mathlib.Data.Real.Pointwise-/
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Real.Sqrt
/-import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Semiquot
import Mathlib.Data.Seq.Computation
import Mathlib.Data.Seq.Parallel
import Mathlib.Data.Seq.Seq
import Mathlib.Data.Seq.WSeq-/
-- import Mathlib.Data.Set.Accumulate
-- import Mathlib.Data.Set.Basic
-- import Mathlib.Data.Set.BoolIndicator
-- import Mathlib.Data.Set.Card
-- import Mathlib.Data.Set.Constructions
-- import Mathlib.Data.Set.Countable
-- import Mathlib.Data.Set.Defs
-- import Mathlib.Data.Set.Enumerate
-- import Mathlib.Data.Set.Equitable
-- import Mathlib.Data.Set.Finite
-- import Mathlib.Data.Set.Function
-- import Mathlib.Data.Set.Functor
-- import Mathlib.Data.Set.Image
-- import Mathlib.Data.Set.Intervals.Basic
-- import Mathlib.Data.Set.Intervals.Disjoint
-- import Mathlib.Data.Set.Intervals.Group
-- import Mathlib.Data.Set.Intervals.Image
-- import Mathlib.Data.Set.Intervals.Infinite
-- import Mathlib.Data.Set.Intervals.Instances
-- import Mathlib.Data.Set.Intervals.IsoIoo
-- import Mathlib.Data.Set.Intervals.Monoid
-- import Mathlib.Data.Set.Intervals.Monotone
-- import Mathlib.Data.Set.Intervals.OrdConnected
-- import Mathlib.Data.Set.Intervals.OrdConnectedComponent
-- import Mathlib.Data.Set.Intervals.OrderEmbedding
-- import Mathlib.Data.Set.Intervals.OrderIso
-- import Mathlib.Data.Set.Intervals.Pi
-- import Mathlib.Data.Set.Intervals.ProjIcc
-- import Mathlib.Data.Set.Intervals.SurjOn
-- import Mathlib.Data.Set.Intervals.UnorderedInterval
-- import Mathlib.Data.Set.Intervals.WithBotTop
-- import Mathlib.Data.Set.Lattice
-- import Mathlib.Data.Set.List
-- import Mathlib.Data.Set.MemPartition
-- import Mathlib.Data.Set.MulAntidiagonal
-- import Mathlib.Data.Set.NAry
-- import Mathlib.Data.Set.Opposite
-- import Mathlib.Data.Set.Pairwise.Basic
-- import Mathlib.Data.Set.Pairwise.Lattice
-- import Mathlib.Data.Set.Pointwise.Basic
-- import Mathlib.Data.Set.Pointwise.BigOperators
-- import Mathlib.Data.Set.Pointwise.Finite
-- import Mathlib.Data.Set.Pointwise.Interval
-- import Mathlib.Data.Set.Pointwise.Iterate
-- import Mathlib.Data.Set.Pointwise.ListOfFn
-- import Mathlib.Data.Set.Pointwise.SMul
-- import Mathlib.Data.Set.Pointwise.Support
-- import Mathlib.Data.Set.Prod
-- import Mathlib.Data.Set.Semiring
-- import Mathlib.Data.Set.Sigma
-- import Mathlib.Data.Set.Subset
-- import Mathlib.Data.Set.Sups
-- import Mathlib.Data.Set.UnionLift
/-import Mathlib.Data.SetLike.Basic
-- import Mathlib.Data.SetLike.Fintype
-- import Mathlib.Data.Setoid.Basic
-- import Mathlib.Data.Setoid.Partition
import Mathlib.Data.Sigma.Basic
import Mathlib.Data.Sigma.Interval
import Mathlib.Data.Sigma.Lex
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sign
import Mathlib.Data.Stream.Defs
import Mathlib.Data.Stream.Init
import Mathlib.Data.String.Basic
import Mathlib.Data.String.Defs
import Mathlib.Data.String.Lemmas
import Mathlib.Data.Subtype
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Sum.Interval
import Mathlib.Data.Sum.Lattice
import Mathlib.Data.Sum.Order
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Data.Tree
import Mathlib.Data.TwoPointing
import Mathlib.Data.TypeMax
import Mathlib.Data.TypeVec
import Mathlib.Data.UInt
import Mathlib.Data.ULift
import Mathlib.Data.UnionFind-/
-- import Mathlib.Data.Vector
-- import Mathlib.Data.Vector.Basic
-- import Mathlib.Data.Vector.MapLemmas
-- import Mathlib.Data.Vector.Mem
-- import Mathlib.Data.Vector.Snoc
-- import Mathlib.Data.Vector.Zip
-- import Mathlib.Data.Vector3
/-import Mathlib.Data.W.Basic
import Mathlib.Data.W.Cardinal
import Mathlib.Data.W.Constructions
import Mathlib.Data.ZMod.Algebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Coprime
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Factorial
import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.Data.ZMod.Module
import Mathlib.Data.ZMod.Parity
import Mathlib.Data.ZMod.Quotient
import Mathlib.Data.ZMod.Units-/
