import TernarySeptic.Lines
import TernarySeptic.Lifting

/-!
# The binary first polar of a septic with an apolar double line

Work in the ternary ring throughout. The subspace of multiples of L
records precisely the ambiguity in a binary test on the line L = 0.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

noncomputable section
namespace TernarySeptic.Double
open MvPolynomial Module

abbrev Functional := Polynomial →ₗ[ℂ] ℂ

def polar (F L : Polynomial) : Functional :=
  (pairing F).comp (LinearMap.mul ℂ Polynomial L)

theorem polar_apply (F L D : Polynomial) :
    polar F L D = pairing F (L * D) := rfl

def kills (f : Functional) (d : ℕ) (q : Polynomial) : Prop :=
  q.IsHomogeneous d ∧ ∀ D : Polynomial, D.IsHomogeneous (6 - d) → f (q * D) = 0

def binary (f : Functional) (L : Polynomial) : Prop :=
  ∀ D : Polynomial, D.IsHomogeneous 5 → f (L * D) = 0

def minimal (f : Functional) (L : Polynomial) (d : ℕ) : Prop :=
  ∀ q : Polynomial, kills f d q → L ∣ q

def multiples (L : Polynomial) (d : ℕ) : Submodule ℂ (Forms d) where
  carrier := {D | L ∣ D.val}
  zero_mem' := dvd_zero _
  add_mem' := fun h g => dvd_add h g
  smul_mem' c D h := by
    change L ∣ c • D.val
    rw [MvPolynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right h _

theorem divide_line {L P : Polynomial} {d : ℕ} (hL : L.IsHomogeneous 1)
    (hd : 1 ≤ d) (hP : P.IsHomogeneous d) (h : L ∣ P) :
    ∃ T : Polynomial, T.IsHomogeneous (d - 1) ∧ P = L * T := by
  obtain ⟨R, hR⟩ := h
  refine ⟨homogeneousComponent (d - 1) R, homogeneousComponent_mem _ _, ?_⟩
  rw [← homogeneousComponent_mul_left hd hL, ← hR, homogeneousComponent_of_mem hP,
    if_pos rfl]

private def multiply {d k n : ℕ} {q : Polynomial} (hq : q.IsHomogeneous d)
    (he : d + k = n) : Forms k →ₗ[ℂ] Forms n where
  toFun D := ⟨q * D.val, he ▸ hq.mul (show D.val.IsHomogeneous k from D.property)⟩
  map_add' D E := Subtype.ext (mul_add q D.val E.val)
  map_smul' c D := Subtype.ext (show q * (c • D.val) = c • (q * D.val) by rw [mul_smul_comm])

theorem dim_multiples {L : Polynomial} (hL : L.IsHomogeneous 1) (hn : L ≠ 0)
    (d : ℕ) (hd : 1 ≤ d) :
    finrank ℂ (multiples L d) = (d - 1 + 2).choose 2 := by
  let M := multiply hL (show 1 + (d - 1) = d by omega)
  have hi : Function.Injective M := by
    intro D E he
    exact Subtype.ext (mul_left_cancel₀ hn (congrArg Subtype.val he))
  have he : multiples L d = LinearMap.range M := by
    ext D
    constructor
    · intro h
      obtain ⟨T, hT, he⟩ := divide_line hL hd (show D.val.IsHomogeneous d from D.property) h
      exact ⟨⟨T, hT⟩, Subtype.ext he.symm⟩
    · rintro ⟨E, rfl⟩
      exact ⟨E.val, rfl⟩
  rw [he, LinearMap.finrank_range_of_inj hi, finrank_forms]

theorem ker_iff {f : Functional} {k n : ℕ} {D : Forms k} (hk : k + n = 6) :
    D ∈ LinearMap.ker (contraction f k n) ↔ kills f k D.val := by
  rw [LinearMap.mem_ker]
  unfold kills
  rw [show 6 - k = n by omega]
  constructor
  · intro h
    exact ⟨D.property, fun E hE => LinearMap.congr_fun h (⟨E, hE⟩ : Forms n)⟩
  · rintro ⟨_, h⟩
    exact LinearMap.ext (fun E => h E.val E.property)

theorem multiple_kills {f : Functional} {L : Polynomial} (hL : L.IsHomogeneous 1)
    (hf : binary f L) {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 6)
    {D : Polynomial} (hD : D.IsHomogeneous d) (h : L ∣ D) : kills f d D := by
  refine ⟨hD, ?_⟩
  obtain ⟨T, hT, he⟩ := divide_line hL hd hD h
  intro E hE
  have hTE := hT.mul hE
  rw [show d - 1 + (6 - d) = 5 by omega] at hTE
  rw [he, mul_assoc, hf _ hTE]

/-- A binary sextic has a nontrivial quartic relation on the line. -/
theorem quartic_relation {f : Functional} {L : Polynomial} (hL : L.IsHomogeneous 1)
    (hn : L ≠ 0) (hf : binary f L) : ¬ minimal f L 4 := by
  intro hm
  have h1 : LinearMap.ker (contraction f 4 2) ≤ multiples L 4 :=
    fun D h => hm _ ((ker_iff (k := 4) (n := 2) rfl).mp h)
  have h2 : multiples L 2 ≤ LinearMap.ker (contraction f 2 4) :=
    fun D h => (ker_iff (k := 2) (n := 4) rfl).mpr (multiple_kills hL hf (by decide) (by decide) D.property h)
  have a := Submodule.finrank_mono h1
  have b := Submodule.finrank_mono h2
  have c := (contraction f 4 2).finrank_range_add_finrank_ker
  have d := (contraction f 2 4).finrank_range_add_finrank_ker
  rw [contraction_rank_symm] at c
  rw [dim_multiples hL hn 4 (by decide)] at a
  rw [dim_multiples hL hn 2 (by decide)] at b
  rw [finrank_forms] at c d
  norm_num [Nat.choose] at a b c d
  omega

private theorem binary_rank {f : Functional} {L : Polynomial} {k n : ℕ}
    (hk : 1 ≤ k) (he : k + n = 6) (hL : L.IsHomogeneous 1) (hn : L ≠ 0)
    (hm : minimal f L k) :
    finrank ℂ (LinearMap.ker (contraction f n k)) + (k+2).choose 2 ≤
      (n+2).choose 2 + (k-1+2).choose 2 := by
  have h : LinearMap.ker (contraction f k n) ≤ multiples L k :=
    fun D hd => hm _ ((ker_iff he).mp hd)
  have hle := Submodule.finrank_mono h
  rw [dim_multiples hL hn k hk] at hle
  have e := (contraction f k n).finrank_range_add_finrank_ker
  have e' := (contraction f n k).finrank_range_add_finrank_ker
  rw [contraction_rank_symm, finrank_forms] at e
  rw [finrank_forms] at e'
  omega

/-- In degree 7-a all relations are generated by L and the degree-a
binary relation q. Projection to the second factor embeds the module
of syzygies in the subspace of multiples of L. -/
theorem complementary_relation {f : Functional} {L q : Polynomial} {a : ℕ}
    (ha : 2 ≤ a) (ha' : a ≤ 3) (hL : L.IsHomogeneous 1) (hp : Prime L)
    (hf : binary f L) (hm : minimal f L (a-1)) (hq : kills f a q) (hn : ¬ L ∣ q)
    {P : Polynomial} (hP : kills f (7-a) P) :
    ∃ A B : Polynomial, A.IsHomogeneous (6-a) ∧ B.IsHomogeneous (7-2*a) ∧
      P = L * A + q * B := by
  let M := (multiply hL (show 1 + (6-a) = 7-a by omega)).coprod
    (multiply hq.1 (show a + (7-2*a) = 7-a by omega))
  let K := LinearMap.ker (contraction f (7-a) (a-1))
  have hker (U : LinearMap.ker M) : L * U.val.1.val + q * U.val.2.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp U.property)
  let J : LinearMap.ker M →ₗ[ℂ] Forms (7-2*a) :=
    (LinearMap.snd ℂ _ _).comp (LinearMap.ker M).subtype
  have hJ : Function.Injective J := by
    intro U V h
    have he : U.val.2 = V.val.2 := h
    have hu := hker U
    rw [he, ← hker V] at hu
    exact Subtype.ext (Prod.ext (Subtype.ext (mul_left_cancel₀ hp.ne_zero
      (add_right_cancel hu))) he)
  have hle : LinearMap.range J ≤ multiples L (7-2*a) := by
    rintro D ⟨U, rfl⟩
    have hd : L ∣ q * U.val.2.val := by
      rw [eq_neg_of_add_eq_zero_right (hker U)]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    exact (hp.dvd_or_dvd hd).resolve_left hn
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hJ, dim_multiples hL hp.ne_zero (7-2*a) (by omega)] at hdim
  have hM : LinearMap.range M ≤ K := by
    rintro _ ⟨⟨A,B⟩, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro H
    change f ((L * A.val + q * B.val) * H.val) = 0
    have hx : (A.val * H.val).IsHomogeneous 5 := by
      have h := (show A.val.IsHomogeneous (6-a) from A.property).mul
        (show H.val.IsHomogeneous (a-1) from H.property)
      rwa [show 6-a + (a-1) = 5 by omega] at h
    have hy : (B.val * H.val).IsHomogeneous (6-a) := by
      have h := (show B.val.IsHomogeneous (7-2*a) from B.property).mul
        (show H.val.IsHomogeneous (a-1) from H.property)
      rwa [show 7-2*a + (a-1) = 6-a by omega] at h
    rw [add_mul, map_add, mul_assoc, mul_assoc, hf _ hx, hq.2 _ hy, add_zero]
  have he : LinearMap.range M = K := by
    apply Submodule.eq_of_le_of_finrank_le hM
    have hd := M.finrank_range_add_finrank_ker
    rw [finrank_prod, finrank_forms, finrank_forms] at hd
    have hkb := binary_rank (by omega : 1 ≤ a - 1) (by omega : a-1+(7-a) = 6) hL hp.ne_zero hm
    change finrank ℂ K + _ ≤ _ at hkb
    have count : (7-a+2).choose 2 + (a-1-1+2).choose 2 + (7-2*a-1+2).choose 2 =
        (a-1+2).choose 2 + (6-a+2).choose 2 + (7-2*a+2).choose 2 := by
      interval_cases a <;> decide
    omega
  have hmem : (⟨P,hP.1⟩ : Forms (7-a)) ∈ K := (ker_iff (k := 7-a) (n := a-1) (by omega)).mpr hP
  rw [← he] at hmem
  obtain ⟨⟨A,B⟩, hAB⟩ := hmem
  exact ⟨A.val, B.val, A.property, B.property, (congrArg Subtype.val hAB).symm⟩

end TernarySeptic.Double
end
