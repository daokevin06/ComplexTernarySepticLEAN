import TernarySeptic.Saturation
import TernarySeptic.FiniteBase

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial

namespace Transverse

/-- Modulo an ideal containing the differences between variables and their
images, the corresponding substitution leaves every polynomial unchanged. -/
private theorem substitution (I : Ideal Polynomial) (f : Fin 3 → Polynomial)
    (hf : ∀ i, X i - f i ∈ I) (P : Polynomial) :
    P - aeval f P ∈ I := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    change C a - C a ∈ I
    rw [sub_self]
    exact I.zero_mem
  | add P Q hP hQ =>
    rw [map_add, add_sub_add_comm]
    exact I.add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, aeval_X]
    have e : P * X i - aeval f P * f i =
        (P - aeval f P) * X i + aeval f P * (X i - f i) := by ring
    rw [e]
    exact I.add_mem (I.mul_mem_right _ hP) (I.mul_mem_left _ (hf i))

/-- Two linear equations generate the ideal of the line through a nonzero vector. -/
private theorem ray_ideal (p : Fin 3 → ℂ) (hp : p ≠ 0) :
    ∃ L M : Polynomial, eval p L = 0 ∧ eval p M = 0 ∧
      ∀ P : Polynomial, (∀ c : ℂ, eval (c • p) P = 0) → P ∈ Ideal.span {L, M} := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hp
  change p k ≠ 0 at hk
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    fin_cases k
    · exact ⟨1, 2, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨0, 1, by decide⟩
  let f (l : Fin 3) : Polynomial := C (p l / p k) * X k
  let L (l : Fin 3) : Polynomial := X l - f l
  have hL (l : Fin 3) : eval p (L l) = 0 := by
    unfold L f
    rw [map_sub, map_mul, eval_X, eval_C, eval_X, div_mul_cancel₀ _ hk, sub_self]
  refine ⟨L i, L j, hL i, hL j, ?_⟩
  intro P hP
  have he : aeval f P = 0 := by
    apply MvPolynomial.funext_iff.mpr
    intro x
    change eval x (eval₂ C f P) = eval x 0
    rw [← eval_assoc, map_zero]
    have hfx : eval x ∘ f = (x k / p k) • p := by
      funext l
      change eval x (C (p l / p k) * X k) = (x k / p k) * p l
      rw [map_mul, eval_C, eval_X]
      ring
    rw [hfx, hP]
  have hf (l : Fin 3) : X l - f l ∈ Ideal.span {L i, L j} := by
    change L l ∈ Ideal.span {L i, L j}
    rcases hij l with hi | hj | hkl
    · exact Ideal.subset_span (by simp [hi])
    · exact Ideal.subset_span (by simp [hj])
    · have hz : L l = 0 := by
        rw [hkl]
        unfold L f
        rw [div_self hk, map_one, one_mul, sub_self]
      rw [hz]
      exact Ideal.zero_mem _
  simpa only [he, sub_zero] using substitution _ f hf P

private theorem derivative_at {p : Fin 3 → ℂ} {L M : Polynomial}
    (hl : eval p L = 0) (hm : eval p M = 0)
    {q A B : Polynomial} (hq : A * L + B * M = q) (i : Fin 3) :
    eval p (pderiv i q) = eval p A * eval p (pderiv i L) + eval p B * eval p (pderiv i M) := by
  rw [← hq]
  simp only [map_add, pderiv_mul, map_mul, hl, hm, mul_zero, zero_add]

/-- The determinant of the coefficients of two local equations is nonzero
at a transverse intersection and kills the ray ideal modulo the pair. -/
theorem local_multiplier {q r D : Polynomial} {p : Fin 3 → ℂ}
    (hp : p ≠ 0) (hq : ∀ c : ℂ, eval (c • p) q = 0) (hr : ∀ c : ℂ, eval (c • p) r = 0)
    (hD : ∀ c : ℂ, eval (c • p) D = 0) {i j : Fin 3}
    (ht : eval p (pderiv i q * pderiv j r - pderiv j q * pderiv i r) ≠ 0) :
    ∃ H : Polynomial, eval p H ≠ 0 ∧ H * D ∈ Ideal.span {q, r} := by
  obtain ⟨L, M, hl, hm, h⟩ := ray_ideal p hp
  obtain ⟨A, B, he⟩ := Ideal.mem_span_pair.mp (h q hq)
  obtain ⟨U, V, hu⟩ := Ideal.mem_span_pair.mp (h r hr)
  obtain ⟨S, T, hd⟩ := Ideal.mem_span_pair.mp (h D hD)
  refine ⟨A * V - B * U, ?_, ?_⟩
  · have e : eval p (pderiv i q * pderiv j r - pderiv j q * pderiv i r) =
        eval p (A * V - B * U) *
          eval p (pderiv i L * pderiv j M - pderiv j L * pderiv i M) := by
      simp only [map_sub, map_mul, derivative_at hl hm he, derivative_at hl hm hu]
      ring
    exact fun hz => ht (by rw [e, hz, zero_mul])
  · apply Ideal.mem_span_pair.mpr
    refine ⟨S * V - T * U, T * A - S * B, ?_⟩
    rw [← he, ← hu, ← hd]
    ring

def multipliers (I : Ideal Polynomial) (D : Polynomial) : Ideal Polynomial where
  carrier := {H | H * D ∈ I}
  zero_mem' := by
    change (0 : Polynomial) * D ∈ I
    rw [zero_mul]
    exact I.zero_mem
  add_mem' := by
    intro A B hA hB
    change (A + B) * D ∈ I
    rw [add_mul]
    exact I.add_mem hA hB
  smul_mem' := by
    intro A B hB
    change A * B * D ∈ I
    rw [mul_assoc]
    exact I.mul_mem_left A hB

end Transverse

open Transverse

/-- For coprime homogeneous equations, transversality off the vertex makes
the full homogeneous ideal radical. -/
theorem radical_of_transverse {q r : Polynomial} {a b : ℕ}
    (hq : q.IsHomogeneous a) (hr : r.IsHomogeneous b) (hc : IsRelPrime q r)
    (ht : ∀ p : Fin 3 → ℂ, p ≠ 0 → eval p q = 0 → eval p r = 0 →
      ∃ i j : Fin 3, eval p (pderiv i q * pderiv j r - pderiv j q * pderiv i r) ≠ 0) :
    (Ideal.span {q, r}).IsRadical := by
  let I : Ideal Polynomial := Ideal.span {q, r}
  intro D hD
  change D ∈ I.radical at hD
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)] at hD
  let J := multipliers I D
  have only_vertex (p : Fin 3 → ℂ) (hp : p ∈ zeroLocus ℂ J) : p = 0 := by
    by_contra hn
    have hq' : eval p q = 0 := hp q (I.mul_mem_right D (Ideal.subset_span (by simp)))
    have hr' : eval p r = 0 := hp r (I.mul_mem_right D (Ideal.subset_span (by simp)))
    obtain ⟨i, j, hij⟩ := ht p hn hq' hr'
    have hqc (c : ℂ) : eval (c • p) q = 0 := by
      rw [eval_smul_of_homogeneous hq, hq', mul_zero]
    have hrc (c : ℂ) : eval (c • p) r = 0 := by
      rw [eval_smul_of_homogeneous hr, hr', mul_zero]
    have hDc (c : ℂ) : eval (c • p) D = 0 := by
      apply hD (c • p)
      intro P hP
      obtain ⟨A, B, rfl⟩ := Ideal.mem_span_pair.mp hP
      change eval (c • p) (A * q + B * r) = 0
      rw [map_add, map_mul, map_mul, hqc, hrc, mul_zero, mul_zero, add_zero]
    obtain ⟨H, hh, hm⟩ := local_multiplier hn hqc hrc hDc hij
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
