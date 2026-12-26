import TernarySeptic.SimpleBase

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial

def tangentEval (p v : Fin 3 → ℂ) : Polynomial →ₗ[ℂ] ℂ where
  toFun B := ∑ i, v i * eval p (pderiv i B)
  map_add' B G := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c B := by
    change (∑ i, v i * eval p (pderiv i (c • B))) =
      c * ∑ i, v i * eval p (pderiv i B)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.smul_eq_C_mul, pderiv_C_mul, map_mul, eval_C, mul_left_comm]

theorem tangent_lift_iff (F : Polynomial) (p v : Fin 3 → ℂ) :
    (∃ D : Polynomial, D.IsHomogeneous 3 ∧
      ∀ B : Polynomial, B.IsHomogeneous 4 → pairing F (D * B) = tangentEval p v B) ↔
    (∀ B : Polynomial, Apolar F 4 B → tangentEval p v B = 0) := by
  constructor
  · rintro ⟨D, hD, he⟩ B hB
    rw [← he B hB.1, mul_comm, hB.2 _ hD]
  intro h
  let L := (tangentEval p v).comp (homogeneousSubmodule (Fin 3) ℂ 4).subtype
  have hL : L ∈ LinearMap.range (contraction (pairing F) 3 4) := by
    rw [contraction_range, Submodule.mem_dualAnnihilator]
    intro B hB
    apply h B.val
    refine ⟨B.property, ?_⟩
    intro D hD
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hB) (⟨D, hD⟩ : Forms 3)
  obtain ⟨D, he⟩ := hL
  refine ⟨D.val, D.property, fun B hB => ?_⟩
  exact LinearMap.congr_fun he (⟨B, hB⟩ : Forms 4)

theorem common_direction {F : Polynomial} {p : Fin 3 → ℂ}
    (hp : p ≠ 0)
    (h : ∀ A B : Polynomial, Apolar F 4 A → Apolar F 4 B → ∀ i j : Fin 3,
      eval p (pderiv i A * pderiv j B - pderiv j A * pderiv i B) = 0) :
    ∃ v : Fin 3 → ℂ, (∀ c : ℂ, v ≠ c • p) ∧
      ∀ B : Polynomial, Apolar F 4 B → tangentEval p v B = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hp
  change p k ≠ 0 at hk
  obtain ⟨i, j, hi, hj, hij⟩ : ∃ i j : Fin 3, i ≠ k ∧ j ≠ k ∧ i ≠ j := by
    fin_cases k
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
  have hv : ∃ u w : ℂ, (u ≠ 0 ∨ w ≠ 0) ∧ ∀ B : Polynomial, Apolar F 4 B →
      u * eval p (pderiv i B) + w * eval p (pderiv j B) = 0 := by
    by_cases hh : ∀ A : Polynomial, Apolar F 4 A → eval p (pderiv i A) = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      intro B hB
      rw [hh B hB, mul_zero, zero_mul, add_zero]
    push_neg at hh
    obtain ⟨A, ha, hn⟩ := hh
    refine ⟨-eval p (pderiv j A), eval p (pderiv i A), Or.inr hn, ?_⟩
    intro B hB
    have he := h A B ha hB i j
    rw [map_sub, map_mul, map_mul] at he
    rw [neg_mul, add_comm, ← sub_eq_add_neg, he]
  obtain ⟨u, w, hn, he⟩ := hv
  let v : Fin 3 → ℂ := fun l => (if l = i then u else 0) + (if l = j then w else 0)
  refine ⟨v, ?_, ?_⟩
  · intro c hc
    have hzero : 0 = c * p k := by
      simpa [v, Ne.symm hi, Ne.symm hj] using congrFun hc k
    have hcz := (mul_eq_zero.mp hzero.symm).resolve_right hk
    rw [hcz, zero_smul] at hc
    rcases hn with hu | hw
    · exact hu (by simpa [v, hij] using congrFun hc i)
    · exact hw (by simpa [v, Ne.symm hij] using congrFun hc j)
  intro B hB
  change (∑ l, v l * eval p (pderiv l B)) = 0
  simpa [v, add_mul, Finset.sum_add_distrib, ite_mul] using he B hB

/-- Failure of simple intersection at a quartic base point supplies both
a pure evaluation lift and a genuinely independent tangent lift. -/
theorem rankLE_or_quartic_tangent {F : Polynomial} (hF : Septic F) :
    RankLE F 16 ∨ ∃ p v : Fin 3 → ℂ, p ≠ 0 ∧ (∀ c : ℂ, v ≠ c • p) ∧
      IsBasePoint (pairing F) 3 4 p ∧
      ∃ D : Polynomial, D.IsHomogeneous 3 ∧
        ∀ B : Polynomial, B.IsHomogeneous 4 → pairing F (D * B) = tangentEval p v B := by
  by_cases hs : SimpleQuarticBase F
  · exact Or.inl (rankLE_of_simple_quartic_base hF hs)
  unfold SimpleQuarticBase at hs
  push_neg at hs
  obtain ⟨p, hp, hb, h⟩ := hs
  obtain ⟨v, hv, he⟩ := common_direction hp h
  exact Or.inr ⟨p, v, hp, hv, hb, (tangent_lift_iff F p v).mpr he⟩

end TernarySeptic
end
