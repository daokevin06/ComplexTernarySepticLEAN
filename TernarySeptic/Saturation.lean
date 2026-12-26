import TernarySeptic.Basic

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace TernarySeptic

open MvPolynomial

namespace PairSaturation

private def cut (i : Fin 3) : Polynomial →ₐ[ℂ] Polynomial :=
  aeval (fun j => if i = j then 0 else X j)

private theorem cut_X (i j : Fin 3) :
    cut i (X j) = if i = j then 0 else X j := aeval_X _ _

private theorem cut_C (i : Fin 3) (c : ℂ) : cut i (C c) = C c :=
  (cut i).commutes c

private theorem cut_twice (i : Fin 3) (P : Polynomial) :
    cut i (cut i P) = cut i P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [cut_C, cut_C]
  | add A B ha hb => rw [map_add, map_add, ha, hb]
  | mul_X A j ha =>
    rw [map_mul, map_mul, ha, cut_X]
    split
    · rw [map_zero]
    · next hn => rw [cut_X, if_neg hn]

private theorem cut_dvd (i : Fin 3) (P : Polynomial) : X i ∣ P - cut i P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [cut_C, sub_self]
    exact dvd_zero _
  | add A B ha hb =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X A j ha =>
    rw [map_mul, cut_X]
    split
    · next h =>
        rw [h, mul_zero, sub_zero]
        exact dvd_mul_left _ _
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_left ha _

private theorem dvd_of_cut {i : Fin 3} {P : Polynomial} (h : cut i P = 0) :
    X i ∣ P := by
  simpa only [h, sub_zero] using cut_dvd i P

private abbrev x : Polynomial := X 0
private abbrev y : Polynomial := X 1
private abbrev z : Polynomial := X 2

private theorem syzygy {q R P A B : Polynomial} (hc : IsRelPrime q R)
    (hx : A * q + B * R = x * P) {v : Polynomial}
    (hv : v * P ∈ Ideal.span {q, R}) :
    ∃ D : Polynomial, cut 0 v * cut 0 A = cut 0 R * D := by
  obtain ⟨E, F, he⟩ := Ideal.mem_span_pair.mp hv
  have hd : R ∣ q * (v * A - x * E) := by
    refine ⟨x * F - v * B, ?_⟩
    linear_combination v * hx - x * he
  obtain ⟨D, hD⟩ := hc.symm.dvd_of_dvd_mul_left hd
  refine ⟨cut 0 D, ?_⟩
  have h := congrArg (cut 0) hD
  have h0 : cut 0 x = 0 := by rw [x, cut_X, if_pos rfl]
  rw [map_sub, map_mul, map_mul, h0, zero_mul, sub_zero, map_mul] at h
  exact h

private theorem step_aux {q R P : Polynomial} (hc : IsRelPrime q R) (hR : cut 0 R ≠ 0)
    (hx : x * P ∈ Ideal.span {q, R}) (hy : y * P ∈ Ideal.span {q, R})
    (hz : z * P ∈ Ideal.span {q, R}) : P ∈ Ideal.span {q, R} := by
  obtain ⟨A, B, he⟩ := Ideal.mem_span_pair.mp hx
  obtain ⟨U, hU⟩ := syzygy hc he hy
  obtain ⟨V, hV⟩ := syzygy hc he hz
  have h0 : cut 0 x = 0 := by rw [x, cut_X, if_pos rfl]
  have h1 : cut 0 y = y := by rw [y, cut_X, if_neg (by decide : (0 : Fin 3) ≠ 1)]
  have h2 : cut 0 z = z := by rw [z, cut_X, if_neg (by decide : (0 : Fin 3) ≠ 2)]
  rw [h1] at hU
  rw [h2] at hV
  have hrel : z * U = y * V := by
    apply mul_left_cancel₀ hR
    linear_combination y * hV - z * hU
  have hzero : cut 1 U = 0 := by
    have h := congrArg (cut 1) hrel
    have hzy : cut 1 z = z := by rw [z, cut_X, if_neg (by decide : (1 : Fin 3) ≠ 2)]
    have hyy : cut 1 y = 0 := by rw [y, cut_X, if_pos rfl]
    rw [map_mul, map_mul, hzy, hyy, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (X_ne_zero _)
  obtain ⟨H, hH⟩ := dvd_of_cut hzero
  have hA : cut 0 A = cut 0 R * H := by
    apply mul_left_cancel₀ (show y ≠ 0 from X_ne_zero _)
    rw [hU, hH, mul_left_comm]
  have hB : cut 0 B = -(cut 0 q * H) := by
    have h := congrArg (cut 0) he
    rw [map_add, map_mul, map_mul, map_mul, h0, zero_mul, hA] at h
    apply mul_left_cancel₀ hR
    linear_combination h
  have ha : cut 0 (A - H * R) = 0 := by
    have h := congrArg (cut 0) hA
    rw [cut_twice, map_mul, cut_twice] at h
    rw [map_sub, map_mul, h, mul_comm, sub_self]
  have hb : cut 0 (B + H * q) = 0 := by
    have h := congrArg (cut 0) hB
    rw [cut_twice, map_neg, map_mul, cut_twice] at h
    rw [map_add, map_mul, h, mul_comm (cut 0 H), neg_add_cancel]
  obtain ⟨A', ha'⟩ := dvd_of_cut ha
  obtain ⟨B', hb'⟩ := dvd_of_cut hb
  apply Ideal.mem_span_pair.mpr
  refine ⟨A', B', ?_⟩
  apply mul_left_cancel₀ (show x ≠ 0 from X_ne_zero _)
  change A - H * R = x * A' at ha'
  change B + H * q = x * B' at hb'
  linear_combination he - q * ha' - R * hb'

private theorem step {q R P : Polynomial} (hc : IsRelPrime q R)
    (hx : x * P ∈ Ideal.span {q, R}) (hy : y * P ∈ Ideal.span {q, R})
    (hz : z * P ∈ Ideal.span {q, R}) : P ∈ Ideal.span {q, R} := by
  by_cases hR : cut 0 R = 0
  · have hq : cut 0 q ≠ 0 := by
      intro eq
      have hu := hc (dvd_of_cut eq) (dvd_of_cut hR)
      have h := hu.map (cut 0)
      rw [cut_X, if_pos rfl] at h
      exact not_isUnit_zero h
    rw [Set.pair_comm q R] at hx hy hz ⊢
    exact step_aux hc.symm hq hx hy hz
  exact step_aux hc hR hx hy hz

private theorem powers {q R : Polynomial} (hc : IsRelPrime q R) (a b c : ℕ)
    (P : Polynomial) (hx : x ^ a * P ∈ Ideal.span {q, R})
    (hy : y ^ b * P ∈ Ideal.span {q, R}) (hz : z ^ c * P ∈ Ideal.span {q, R}) :
    P ∈ Ideal.span {q, R} := by
  generalize ht : a + b + c = n
  induction n using Nat.strong_induction_on generalizing a b c P with
  | h n ih =>
    cases a with
    | zero => simpa only [pow_zero, one_mul] using hx
    | succ a =>
      cases b with
      | zero => simpa only [pow_zero, one_mul] using hy
      | succ b =>
        cases c with
        | zero => simpa only [pow_zero, one_mul] using hz
        | succ c =>
          apply step hc
          · apply ih (a + (b + 1) + (c + 1)) (by omega) a (b + 1) (c + 1)
            · rwa [← mul_assoc, ← pow_succ]
            · rw [mul_left_comm]
              exact Ideal.mul_mem_left _ _ hy
            · rw [mul_left_comm]
              exact Ideal.mul_mem_left _ _ hz
            · rfl
          · apply ih ((a + 1) + b + (c + 1)) (by omega) (a + 1) b (c + 1)
            · rw [mul_left_comm]
              exact Ideal.mul_mem_left _ _ hx
            · rwa [← mul_assoc, ← pow_succ]
            · rw [mul_left_comm]
              exact Ideal.mul_mem_left _ _ hz
            · rfl
          · apply ih ((a + 1) + (b + 1) + c) (by omega) (a + 1) (b + 1) c
            · rw [mul_left_comm]
              exact Ideal.mul_mem_left _ _ hx
            · rw [mul_left_comm]
              exact Ideal.mul_mem_left _ _ hy
            · rwa [← mul_assoc, ← pow_succ]
            · rfl

end PairSaturation

/-- A coprime pair of plane equations is saturated at the irrelevant ideal. -/
theorem pair_saturated {q R P : Polynomial} (hc : IsRelPrime q R)
    (h : ∀ i : Fin 3, ∃ n : ℕ, X i ^ n * P ∈ Ideal.span {q, R}) :
    P ∈ Ideal.span {q, R} := by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  obtain ⟨c, hc'⟩ := h 2
  exact PairSaturation.powers hc a b c P ha hb hc'

end TernarySeptic
end
