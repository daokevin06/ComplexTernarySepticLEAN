import TernarySeptic.Basic

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

noncomputable section
namespace TernarySeptic

open Cardinal KaehlerDifferential
open scoped nonZeroDivisors

/-- Over a formally étale extension of a polynomial algebra, the
differentials of the variables still form a basis. Pick a coordinate
outside the supports of the finitely many prescribed differentials. -/
private theorem derivation_from_basis {ι : Type} [Infinite ι]
    [Algebra (MvPolynomial ι ℚ) ℂ] [IsScalarTower ℚ (MvPolynomial ι ℚ) ℂ]
    [Algebra.FormallyEtale (MvPolynomial ι ℚ) ℂ] (s : Finset ℂ) :
    ∃ (d : Derivation ℚ ℂ ℂ) (t : ℂ), d t ≠ 0 ∧ ∀ x ∈ s, d x = 0 := by
  classical
  let P := MvPolynomial ι ℚ
  let e := tensorKaehlerEquivOfFormallyEtale ℚ P ℂ
  let b := ((mvPolynomialBasis ℚ ι).baseChange ℂ).map e
  let U := s.biUnion fun x => (b.repr (D ℚ ℂ x)).support
  obtain ⟨i, hi⟩ := U.exists_notMem
  let t : ℂ := algebraMap P ℂ (MvPolynomial.X i)
  have h : D ℚ ℂ t = b i := by
    apply e.symm.injective
    unfold b
    rw [Module.Basis.map_apply, LinearEquiv.symm_apply_apply, Module.Basis.baseChange_apply,
      mvPolynomialBasis_apply]
    exact tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℚ P ℂ (MvPolynomial.X i)
  refine ⟨(b.coord i).compDer (D ℚ ℂ), t, ?_, ?_⟩
  · change b.repr (D ℚ ℂ t) i ≠ 0
    rw [h, b.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero
  intro x hx
  change b.repr (D ℚ ℂ x) i = 0
  by_contra hn
  exact hi (Finset.mem_biUnion.mpr ⟨x, hx, Finsupp.mem_support_iff.mpr hn⟩)

private def fractionEquiv {k K ι : Type} [Field k] [Field K] [Algebra k K]
    {x : ι → K} (hx : AlgebraicIndependent k x) :
    FractionRing (MvPolynomial ι k) ≃+* IntermediateField.adjoin k (Set.range x) :=
  hx.aevalEquivField.toRingEquiv

/-- A complex transcendence basis over the rationals is infinite. The
extension from its polynomial ring to the complex numbers is a localization
followed by a separable algebraic field extension. -/
theorem exists_scalar_derivation (s : Finset ℂ) :
    ∃ (d : Derivation ℚ ℂ ℂ) (t : ℂ), d t ≠ 0 ∧ ∀ x ∈ s, d x = 0 := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hu : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor _
  have hcard : #ℂ = #B :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hB
      (by simp) hu
  haveI : Infinite B := Cardinal.aleph0_le_mk_iff.mp (hu.le.trans_eq hcard)
  let P := MvPolynomial B ℚ
  let F := IntermediateField.adjoin ℚ (Set.range ((↑) : B → ℂ))
  let e : FractionRing P ≃+* F := fractionEquiv hB.1
  letI : Algebra P F := (e.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  haveI : IsLocalization P⁰ F :=
    (IsLocalization.isLocalization_iff_of_ringEquiv P⁰ e).mp inferInstance
  haveI : Algebra.FormallyEtale P F := Algebra.FormallyEtale.of_isLocalization P⁰
  haveI : Algebra.IsAlgebraic F ℂ := hB.isAlgebraic_field
  haveI : Algebra.FormallyEtale F ℂ := Algebra.FormallyEtale.of_isSeparable F ℂ
  letI : Algebra P ℂ := ((algebraMap F ℂ).comp (algebraMap P F)).toAlgebra
  haveI : IsScalarTower P F ℂ := .of_algebraMap_eq' rfl
  haveI : Algebra.FormallyEtale P ℂ := Algebra.FormallyEtale.comp P F ℂ
  haveI : IsScalarTower ℚ P ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact derivation_from_basis (ι := B) s

end TernarySeptic
end
