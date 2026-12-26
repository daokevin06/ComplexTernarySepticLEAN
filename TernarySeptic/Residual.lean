import TernarySeptic.Transverse

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial Transverse

/-- A multiplier nonvanishing on the part cut out by L removes that
part of a complete intersection. Away from L it suffices that the
curves meet transversely. -/
theorem residual_mem {q R S L D : Polynomial}
    (hq : q.IsHomogeneous 4) (hr : R.IsHomogeneous 5) (hc : IsRelPrime q R)
    (hs : L * S ∈ Ideal.span {q,R})
    (ht : ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → eval p R = 0 → eval p L ≠ 0 →
      ∃ i j, eval p (pderiv i q * pderiv j R - pderiv j q * pderiv i R) ≠ 0)
    (hn : ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → eval p R = 0 → eval p L = 0 →
      eval p S ≠ 0)
    (hd : D.IsHomogeneous 7)
    (hz : ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → eval p R = 0 → eval p L ≠ 0 →
      eval p D = 0) :
    L * D ∈ Ideal.span {q,R} := by
  let I : Ideal Polynomial := Ideal.span {q,R}
  let J := multipliers I (L * D)
  have only_vertex (p : Fin 3 → ℂ) (hp : p ∈ zeroLocus ℂ J) : p = 0 := by
    by_contra hpn
    have hq' : eval p q = 0 := hp q (I.mul_mem_right _ (Ideal.subset_span (by simp)))
    have hr' : eval p R = 0 := hp R (I.mul_mem_right _ (Ideal.subset_span (by simp)))
    by_cases hl : eval p L = 0
    · apply hn p hpn hq' hr' hl
      apply hp S
      change S * (L * D) ∈ I
      rw [← mul_assoc, mul_comm S L]
      exact I.mul_mem_right D hs
    obtain ⟨i, j, hij⟩ := ht p hpn hq' hr' hl
    have hqc (c : ℂ) : eval (c • p) q = 0 := by
      rw [eval_smul_of_homogeneous hq, hq', mul_zero]
    have hrc (c : ℂ) : eval (c • p) R = 0 := by
      rw [eval_smul_of_homogeneous hr, hr', mul_zero]
    have hdc (c : ℂ) : eval (c • p) (L * D) = 0 := by
      rw [map_mul, eval_smul_of_homogeneous hd, hz p hpn hq' hr' hl, mul_zero, mul_zero]
    obtain ⟨H, hh, hm⟩ := local_multiplier hpn hqc hrc hdc hij
    exact hh (hp H hm)
  apply pair_saturated hc
  intro i
  have h : X i ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro p hp
    change eval p (X i) = 0
    rw [eval_X]
    exact congrFun (only_vertex p hp) i
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn⟩

end TernarySeptic
end
