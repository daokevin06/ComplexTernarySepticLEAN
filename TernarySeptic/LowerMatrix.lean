import TernarySeptic.Basic

/-!
# The lower bound via off-line moments

This specializes the off-line length estimate to the witness by triangular
moment matrices, adapting the factorization from TernarySextic.Complex.Lower.
The rectangle 0 ≤ i ≤ 2, 0 ≤ j ≤ 4 provides fifteen pivots. Either nonzero
off-line moment at (7,0) or (6,1) supplies two more. Otherwise the terms on
the line must carry a nonzero (6,1) moment with vanishing (7,0) moment.
-/

set_option autoImplicit false
set_option warningAsError true

namespace TernarySeptic

namespace Lower

noncomputable section

private def mom (s : Finset (Fin 16)) (w u v : Fin 16 → ℂ) (p : ℕ × ℕ) : ℂ :=
  ∑ k ∈ s, w k * u k ^ p.1 * v k ^ p.2

/-- Factor the triangular moment matrix through the coordinates in the support. -/
private theorem pivot_count (s : Finset (Fin 16)) (w u v : Fin 16 → ℂ)
    {n : ℕ} (a b : Fin n → ℕ × ℕ) (p : ℕ × ℕ)
    (hd : ∀ i, a i + b i = (2, 4) ∨ a i + b i = p)
    (hz : ∀ i j, i < j →
      (a i + b j).1 + (a i + b j).2 ≤ 6 ∧ a i + b j ≠ (2, 4))
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 6 → q ≠ (2, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (2, 4) ≠ 0)
    (hp : mom s w u v p ≠ 0) : n ≤ s.card := by
  let A : Matrix (Fin n) ↥s ℂ :=
    Matrix.of fun i k ↦ w k * u k ^ (a i).1 * v k ^ (a i).2
  let B : Matrix ↥s (Fin n) ℂ :=
    Matrix.of fun k j ↦ u k ^ (b j).1 * v k ^ (b j).2
  have entry (i j : Fin n) : (A * B) i j = mom s w u v (a i + b j) := by
    rw [Matrix.mul_apply, mom, ← Finset.sum_coe_sort (s := s)]
    apply Finset.sum_congr rfl
    intro k _
    change (w k * u k ^ (a i).1 * v k ^ (a i).2) * (u k ^ (b j).1 * v k ^ (b j).2) =
      w k * u k ^ ((a i).1 + (b j).1) * v k ^ ((a i).2 + (b j).2)
    simp only [pow_add]
    ring
  have ht : (A * B).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    rw [entry]
    exact h₀ _ (hz i j hlt).1 (hz i j hlt).2
  have hdet : (A * B).det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular _ ht]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [entry]
    rcases hd i with e | e
    · rw [e]
      exact h₁
    · rw [e]
      exact hp
  have hu : IsUnit (A * B) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin, Fintype.card_coe] at hr

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
private theorem fifteen (s : Finset (Fin 16)) (w u v : Fin 16 → ℂ)
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 6 → q ≠ (2, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (2, 4) ≠ 0) : 15 ≤ s.card := by
  exact pivot_count s w u v (n := 15)
      ![(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (2,1), (1,2), (0,3), (2,2), (1,3), (0,4), (2,3), (1,4), (2,4)]
      ![(2,4), (1,4), (2,3), (0,4), (1,3), (2,2), (0,3), (1,2), (2,1), (0,2), (1,1), (2,0), (0,1), (1,0), (0,0)]
      (2, 4) (by decide +kernel) (by decide +kernel) h₀ h₁ h₁

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
private theorem seventeen7 (s : Finset (Fin 16)) (w u v : Fin 16 → ℂ)
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 6 → q ≠ (2, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (2, 4) ≠ 0)
    (hp : mom s w u v (7, 0) ≠ 0) : 17 ≤ s.card := by
  exact pivot_count s w u v (n := 17)
      ![(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (3,0), (2,1), (1,2), (0,3), (4,0), (2,2), (1,3), (0,4), (2,3), (1,4), (2,4)]
      ![(2,4), (1,4), (2,3), (0,4), (1,3), (2,2), (4,0), (0,3), (1,2), (2,1), (3,0), (0,2), (1,1), (2,0), (0,1), (1,0), (0,0)]
      (7, 0) (by decide +kernel) (by decide +kernel) h₀ h₁ hp

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
private theorem seventeen6 (s : Finset (Fin 16)) (w u v : Fin 16 → ℂ)
    (h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 6 → q ≠ (2, 4) → mom s w u v q = 0)
    (h₁ : mom s w u v (2, 4) ≠ 0)
    (hp : mom s w u v (6, 1) ≠ 0) : 17 ≤ s.card := by
  exact pivot_count s w u v (n := 17)
      ![(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), (3,0), (2,1), (1,2), (0,3), (3,1), (2,2), (1,3), (0,4), (2,3), (1,4), (2,4)]
      ![(2,4), (1,4), (2,3), (0,4), (1,3), (2,2), (3,1), (0,3), (1,2), (2,1), (3,0), (0,2), (1,1), (2,0), (0,1), (1,0), (0,0)]
      (6, 1) (by decide +kernel) (by decide +kernel) h₀ h₁ hp

/-- One summand supported on the line cannot carry the second moment alone. -/
private theorem binary_one (s : Finset (Fin 16)) (c y z : Fin 16 → ℂ)
    (hc : s.card ≤ 1)
    (h0 : (∑ i ∈ s, c i * y i ^ 7) = 0) :
    (∑ i ∈ s, c i * y i ^ 6 * z i) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hz := Finset.eq_of_card_le_one_of_sum_eq hc h0 i hi
  rcases mul_eq_zero.mp hz with e | e
  · simp [e]
  · have hy : y i = 0 := by
      by_contra hn
      exact pow_ne_zero 7 hn e
    simp [hy]

end
end Lower

open Lower

/-- The normalized coefficients of the witness cannot come from sixteen summands. -/
theorem moments_impossible (c x y z : Fin 16 → ℂ)
    (h : ∀ i j : ℕ, i + j ≤ 7 →
      (∑ k, c k * x k ^ (7 - (i + j)) * y k ^ i * z k ^ j) =
        (if i = 2 ∧ j = 4 then (1 : ℂ) / 105 else
          if i = 6 ∧ j = 1 then (1 : ℂ) / 7 else 0)) : False := by
  classical
  let s := Finset.univ.filter fun k ↦ x k ≠ 0
  let w := fun k ↦ c k * x k ^ 7
  let u := fun k ↦ y k / x k
  let v := fun k ↦ z k / x k
  have restricted (i j : ℕ) (hij : i + j ≤ 7) :
      mom s w u v (i, j) =
        ∑ k ∈ s, c k * x k ^ (7 - (i + j)) * y k ^ i * z k ^ j := by
    unfold mom
    apply Finset.sum_congr rfl
    intro k hk
    have hx := (Finset.mem_filter.mp hk).2
    have ex : x k ^ 7 = x k ^ (7 - (i + j)) * x k ^ i * x k ^ j := by
      rw [mul_assoc, ← pow_add, ← pow_add, Nat.sub_add_cancel hij]
    dsimp [w, u, v]
    rw [ex, div_pow, div_pow]
    field_simp
  have small (i j : ℕ) (hij : i + j ≤ 6) :
      mom s w u v (i, j) = (if i = 2 ∧ j = 4 then (1 : ℂ) / 105 else 0) := by
    have h7 : i + j ≤ 7 := by omega
    have hn : ¬(i = 6 ∧ j = 1) := by omega
    rw [restricted _ _ h7, Finset.sum_subset (Finset.subset_univ s)
      (f := fun k ↦ c k * x k ^ (7 - (i + j)) * y k ^ i * z k ^ j)]
    · simpa only [if_neg hn] using h i j h7
    · intro k _ hk
      have hx : x k = 0 := by simpa [s] using hk
      have he : 7 - (i + j) ≠ 0 := by omega
      simp [hx, zero_pow he]
  have h₀ : ∀ q : ℕ × ℕ, q.1 + q.2 ≤ 6 → q ≠ (2, 4) → mom s w u v q = 0 := by
    rintro ⟨i, j⟩ hij hne
    rw [small i j hij, if_neg]
    exact fun e ↦ hne (Prod.ext e.1 e.2)
  have h₁ : mom s w u v (2, 4) ≠ 0 := by
    rw [small 2 4 (by decide)]
    norm_num
  have hc : s.card + (sᶜ).card = 16 := by
    simp
  have h15 := fifteen s w u v h₀ h₁
  have hcard : (sᶜ).card ≤ 1 := by omega
  have h7 : mom s w u v (7,0) = 0 := by
    by_contra hn
    have := seventeen7 s w u v h₀ h₁ hn
    omega
  have h6 : mom s w u v (6,1) = 0 := by
    by_contra hn
    have := seventeen6 s w u v h₀ h₁ hn
    omega
  rw [restricted 7 0 (by decide)] at h7
  rw [restricted 6 1 (by decide)] at h6
  have p := h 7 0 (by decide)
  have q := h 6 1 (by decide)
  rw [← Finset.sum_add_sum_compl s, h7, zero_add] at p
  rw [← Finset.sum_add_sum_compl s, h6, zero_add] at q
  norm_num at p q
  have hz := binary_one sᶜ c y z hcard p
  rw [hz] at q
  norm_num at q

end TernarySeptic
