import TernarySeptic.Repeated
import TernarySeptic.FiniteBase
import TernarySeptic.Lines

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial

/-- A degree-one factor of a nonzero form is a line through the origin.
If its constant coefficient were nonzero, scaling any vector on which
its linear part is nonzero would give a root of the form. -/
theorem homogeneous_line_factor {q P : Polynomial} {a : ℕ}
    (hq : q.IsHomogeneous a) (hn : q ≠ 0) (hP : P.totalDegree = 1) (hd : P ∣ q) :
    P.IsHomogeneous 1 := by
  classical
  let c := coeff 0 P
  let L := P - C c
  have hL : L.IsHomogeneous 1 := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hm (by rw [show L = P - C c from rfl, coeff_sub, coeff_zero_C, sub_self])
    have hmP : m ∈ P.support := by
      apply mem_support_iff.mpr
      intro e
      apply hm
      unfold L
      rw [coeff_sub, coeff_C, if_neg (Ne.symm hm0), e, sub_zero]
    have hl : m.degree ≤ P.totalDegree := le_totalDegree hmP
    have hp : m.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff m).mp hm0
    have hd1 : m.degree = 1 := by omega
    rw [Finsupp.degree_eq_weight_one] at hd1
    exact hd1
  have hl : L ≠ 0 := by
    intro h
    have e : P = C c := sub_eq_zero.mp h
    rw [e, totalDegree_C] at hP
    exact Nat.zero_ne_one hP
  have e : P = L + C c := (sub_add_cancel P (C c)).symm
  by_cases hc : c = 0
  · rw [e, hc, map_zero, add_zero]
    exact hL
  exfalso
  apply mul_ne_zero hl hn
  apply MvPolynomial.funext_iff.mpr
  intro p
  rw [map_mul, map_zero]
  by_cases hp : eval p L = 0
  · rw [hp, zero_mul]
  let t := -c / eval p L
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hp
  have hz : eval (t • p) P = 0 := by
    rw [e, map_add, eval_C, eval_smul_of_homogeneous hL, pow_one,
      div_mul_cancel₀ _ hp, neg_add_cancel]
  have hqz : eval (t • p) q = 0 := by
    obtain ⟨R, hr⟩ := hd
    rw [hr, map_mul, hz, zero_mul]
  rw [eval_smul_of_homogeneous hq] at hqz
  rw [(mul_eq_zero.mp hqz).resolve_left (pow_ne_zero _ ht), mul_zero]

/-- In degree two a nonreduced apolar system gives an apolar square. -/
theorem apolar_double_line {F q : Polynomial} (hq : Apolar F 2 q) (hn : q ≠ 0)
    (hbad : ∀ R : Polynomial, Apolar F 2 R → ¬Squarefree R) :
    ∃ P : Polynomial, P.IsHomogeneous 1 ∧ Prime P ∧ Apolar F 2 (P * P) := by
  obtain ⟨P, hp, hd, hdiv⟩ := fixed_repeated_factor (by decide : 2 ≤ 3) hq hn hbad
  have hL := homogeneous_line_factor hq.1 hn hd ((dvd_mul_right P P).trans (hdiv q hq))
  have hs : (P * P).IsHomogeneous 2 := hL.mul hL
  obtain ⟨A, ha⟩ := hdiv q hq
  have e := congrArg (homogeneousComponent 2) ha
  rw [homogeneousComponent_of_mem hq.1, if_pos rfl,
    homogeneousComponent_mul_left (le_refl 2) hs, Nat.sub_self, homogeneousComponent_zero] at e
  have hc : coeff 0 A ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at e
    exact hn e
  refine ⟨P, hL, hp, hs, ?_⟩
  intro D hD
  have hz := hq.2 D hD
  rw [e, mul_comm (P * P), mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul,
    smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hc

/-- Every apolar cubic is the product of the same double line and a linear
form. The linear form is allowed to be zero for the zero cubic. -/
theorem apolar_repeated_cubics {F q : Polynomial} (hq : Apolar F 3 q) (hn : q ≠ 0)
    (hbad : ∀ R : Polynomial, Apolar F 3 R → ¬Squarefree R) :
    ∃ P : Polynomial, P.IsHomogeneous 1 ∧ Prime P ∧
      ∀ R : Polynomial, Apolar F 3 R →
        ∃ L : Polynomial, L.IsHomogeneous 1 ∧ R = P * P * L := by
  obtain ⟨P, hp, hd, hdiv⟩ := fixed_repeated_factor (le_refl 3) hq hn hbad
  have hL := homogeneous_line_factor hq.1 hn hd ((dvd_mul_right P P).trans (hdiv q hq))
  have hs : (P * P).IsHomogeneous 2 := hL.mul hL
  refine ⟨P, hL, hp, ?_⟩
  intro R hr
  obtain ⟨A, hA⟩ := hdiv R hr
  refine ⟨homogeneousComponent 1 A, homogeneousComponent_isHomogeneous _ _, ?_⟩
  have e := congrArg (homogeneousComponent 3) hA
  rw [homogeneousComponent_of_mem hr.1, if_pos rfl,
    homogeneousComponent_mul_left (by decide : 2 ≤ 3) hs] at e
  exact e

/-- The only remaining systems have a fixed double factor in their
lowest nonzero quadratic or cubic piece. -/
def HasDoubleLine (F : Polynomial) : Prop :=
  ∃ P : Polynomial, P.IsHomogeneous 1 ∧ Prime P ∧ Apolar F 2 (P * P)

def HasRepeatedCubics (F : Polynomial) : Prop :=
  (∀ D : Polynomial, Apolar F 2 D → D = 0) ∧
  (∃ q : Polynomial, Apolar F 3 q ∧ q ≠ 0) ∧
  ∃ P : Polynomial, P.IsHomogeneous 1 ∧ Prime P ∧
    ∀ R : Polynomial, Apolar F 3 R → ∃ L : Polynomial, L.IsHomogeneous 1 ∧ R = P * P * L

end TernarySeptic
end
