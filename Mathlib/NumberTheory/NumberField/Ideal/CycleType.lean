module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib

/-!
# CycleType

## Main definitions

* `FooBar`

## Main statements

* `fooBar_unique`

## Notation



## Implementation details



## References

* [F. Bar, *Quuxes*][bibkey]

## Tags

Foobars, barfoos
-/

noncomputable section

open Polynomial NumberField in
public def rootPerm {K : Type*} [Field K] [NumberField K] {P : ℤ[X]} (σ : K ≃ₐ[ℚ] K) :
    Equiv.Perm ((P.map (algebraMap ℤ (𝓞 K))).rootSet (𝓞 K)) := sorry

open Polynomial NumberField UniqueFactorizationMonoid Classical in
public theorem dedekind_cycleType {K : Type*} [Field K] [NumberField K]
    {P : ℤ[X]} (hP : P.Monic) (hsplitsK : (P.map (algebraMap ℤ K)).Splits)
    {F : Type*} [Field F] [Fintype F] -- $\mathbb{F}_p$
    {E : Type*} [Field E] [Fintype E] -- $\mathbb{F}_{\mathfrak{p}} = \mathcal{O}_K / \mathfrak{p}$
    [Algebra F E] [Algebra.IsAlgebraic F E]
    {f : F[X]} (hf1 : f.Monic) (hf2 : f.Separable) (hf3 : (f.map (algebraMap F E)).Splits)
    (mk : 𝓞 K →+* E) -- $\mathcal{O}_K \to \mathbb{F}_{\mathfrak{p}}$
    (h1 : (P.map (algebraMap ℤ (𝓞 K))).map mk = f.map (algebraMap F E))
    (h2 : ((P.map (algebraMap ℤ (𝓞 K))).map mk).Separable)
    (σ : Gal(K/ℚ)) (hσ : ∀ y : 𝓞 K, mk (σ • y) = (mk y) ^ Fintype.card F) :
    (rootPerm (P := P) σ).cycleType
      = ((normalizedFactors f).map Polynomial.natDegree).filter (1 < ·) := by
  sorry
