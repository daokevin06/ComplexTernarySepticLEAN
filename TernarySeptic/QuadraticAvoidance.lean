import TernarySeptic.ChooseChord
import TernarySeptic.CubicPencil
import TernarySeptic.DoubleSystem
import TernarySeptic.LineFactor

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

noncomputable section
namespace TernarySeptic
open MvPolynomial Module UniqueFactorizationMonoid

namespace Secant

private theorem quartic_test {L P : Polynomial} (hL : L.IsHomogeneous 1)
    (hn : L ≠ 0) (hP : P.IsHomogeneous 4) (hPn : P ≠ 0) (F U : Polynomial) :
    ∃ A : Polynomial, A.IsHomogeneous 4 ∧ Independent L P A ∧
      ∀ H : Polynomial, H.IsHomogeneous 1 → pairing F (U * H * A) = 0 := by
  classical
  let f := (pairing F).comp (LinearMap.mul ℂ Polynomial U)
  let B := contraction f 4 1
  let W := Double.multiples L 4
  let v : Forms 4 := ⟨P,hP⟩
  have hdim : 12 ≤ finrank ℂ (LinearMap.ker B) := by
    have a := (contraction f 4 1).finrank_range_add_finrank_ker
    have b := (contraction f 1 4).finrank_range_add_finrank_ker
    rw [contraction_rank_symm, finrank_forms] at a
    rw [finrank_forms] at b
    change 12 ≤ finrank ℂ (LinearMap.ker (contraction f 4 1))
    norm_num [Nat.choose] at a b
    omega
  have he : ¬LinearMap.ker B ≤ W ⊔ Submodule.span ℂ {v} := by
    intro hh
    have hle := Submodule.finrank_mono hh
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℂ {v})
    have hw : finrank ℂ W = 10 := Double.dim_multiples hL hn 4 (by decide)
    have hv : finrank ℂ (Submodule.span ℂ {v}) ≤ 1 := by
      have hn' : v ≠ 0 := fun e => hPn (congrArg Subtype.val e)
      exact le_of_eq (finrank_span_singleton hn')
    omega
  obtain ⟨A, ha, h⟩ : ∃ A ∈ LinearMap.ker B, A ∉ W ⊔ Submodule.span ℂ {v} :=
    Set.not_subset.mp he
  refine ⟨A.val, A.property, ?_, ?_⟩
  · intro c hc
    apply h
    refine Submodule.mem_sup.mpr ⟨A - c • v, ?_, c • v, ?_, sub_add_cancel _ _⟩
    · change L ∣ A.val - c • P
      rw [MvPolynomial.smul_eq_C_mul]
      exact hc
    · exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  intro H hH
  rw [mul_assoc, mul_comm H A.val]
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp ha) (⟨H,hH⟩ : Forms 1)

private theorem test_kills {F R U A : Polynomial}
    (hR : R.IsHomogeneous 3) (hn : R ≠ 0) (hd : U.totalDegree = 2)
    (h : ∀ H : Polynomial, H.IsHomogeneous 1 → pairing F (U * H * A) = 0)
    (hu : U ∣ R) : pairing F (R * A) = 0 := by
  obtain ⟨H,e⟩ := hu
  have he : U * H ≠ 0 := e ▸ hn
  have hl := hR.totalDegree hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp he
  rw [e, totalDegree_mul_of_isDomain h₁ h₂, hd] at hl
  have hH := homogeneous_line_factor hR hn (show H.totalDegree = 1 by omega)
    ⟨U, e.trans (mul_comm _ _)⟩
  rw [e, h H hH]

/-- The codimension-three constraint of killing U times all linear
tests leaves at least twelve quartics. At most eleven restrict to a
multiple of P on the chosen line. -/
theorem avoid_quadratic_divisors {F q L P : Polynomial} (hqn : q ≠ 0)
    (hL : L.IsHomogeneous 1) (hn : L ≠ 0) (hP : P.IsHomogeneous 4) (hPn : P ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (A : ι → Polynomial),
      (∀ i, (A i).IsHomogeneous 4) ∧ (∀ i, Independent L P (A i)) ∧
      ∀ R : Polynomial, R.IsHomogeneous 3 → R ≠ 0 →
        (∀ i, pairing F (R * A i) ≠ 0) → NoCommonQuadric q R := by
  classical
  letI : NormalizationMonoid Polynomial := UniqueFactorizationMonoid.normalizationMonoid
  let T := {U : Polynomial // U.totalDegree = 2 ∧ U ∣ q}
  let N : T → Multiset Polynomial := fun U => normalizedFactors U.val
  have hnz (U : T) : U.val ≠ 0 :=
    fun e => hqn (zero_dvd_iff.mp (e ▸ U.property.2))
  have hf : (Set.range N).Finite := by
    apply (normalizedFactors q).powerset.toFinset.finite_toSet.subset
    rintro _ ⟨U, rfl⟩
    apply Multiset.mem_toFinset.mpr
    exact Multiset.mem_powerset.mpr
      ((dvd_iff_normalizedFactors_le_normalizedFactors (hnz U) hqn).mp U.property.2)
  let ι := ↥(Set.range N)
  choose D hd using fun i : ι => i.property
  choose A ha hi ht using fun i : ι => quartic_test hL hn hP hPn F (D i).val
  refine ⟨ι, hf.fintype, A, ha, hi, ?_⟩
  intro R hR hr hv U hU hu hur
  let u : T := ⟨U,hU,hu⟩
  let i : ι := ⟨N u,u,rfl⟩
  have hass : Associated (D i).val U :=
    (associated_iff_normalizedFactors_eq_normalizedFactors (hnz (D i)) (hnz u)).mpr (hd i)
  exact hv i (test_kills hR hr (D i).property.1 (ht i) (hass.dvd.trans hur))

end Secant
end TernarySeptic
end
