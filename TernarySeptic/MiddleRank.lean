import TernarySeptic.LineFactor

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1000000

noncomputable section
namespace TernarySeptic

open MvPolynomial Module

/-- A positive-degree form is a sum of products of a variable and a form
of the preceding degree. -/
theorem homogeneous_succ_induction {k : ℕ} (P : Polynomial → Prop)
    (hz : P 0) (ha : ∀ U V, P U → P V → P (U + V))
    (hx : ∀ i : Fin 3, ∀ D : Polynomial, D.IsHomogeneous k → P (X i * D))
    (U : Polynomial) (hu : U.IsHomogeneous (k + 1)) : P U := by
  suffices h : P (homogeneousComponent (k + 1) U) by
    rwa [homogeneousComponent_of_mem hu, if_pos rfl] at h
  clear hu
  induction U using MvPolynomial.induction_on with
  | C c =>
    rw [homogeneousComponent_eq_zero (k + 1) (C c : Polynomial) (by
      rw [totalDegree_C]
      omega)]
    exact hz
  | add A B hA hB =>
    rw [map_add]
    exact ha _ _ hA hB
  | mul_X A i _ =>
    rw [mul_comm, homogeneousComponent_mul_left (by omega : 1 ≤ k + 1)
      (isHomogeneous_X ℂ i), Nat.add_sub_cancel]
    exact hx i _ (homogeneousComponent_isHomogeneous _ _)

namespace MiddleRank

private abbrev Functional := Polynomial →ₗ[ℂ] ℂ

private theorem nonzero_row {g : Functional}
    (hn : ¬ ∀ D : Polynomial, D.IsHomogeneous 5 → g D = 0) :
    ∃ j : Fin 3, ∃ H : Polynomial, H.IsHomogeneous 4 ∧ g (X j * H) ≠ 0 := by
  by_contra! h
  apply hn
  intro D hD
  exact homogeneous_succ_induction (k := 4) (fun P => g P = 0) (map_zero _)
    (fun U V hU hV => by
      change g (U + V) = 0
      rw [map_add, hU, hV, add_zero]) h D hD

private theorem integrate_rows (g : Functional) (j : Fin 3) (p : Fin 3 → ℂ)
    (he : ∀ i, ∀ H : Polynomial, H.IsHomogeneous 4 → g (X i * H) = p i * g (X j * H))
    (k : ℕ) (hk : k ≤ 5) (U : Polynomial) (hu : U.IsHomogeneous k) :
    g (U * X j ^ (5 - k)) = eval p U * g (X j ^ 5) := by
  induction k generalizing U with
  | zero =>
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hu.totalDegree_le)
    rw [hc, eval_C, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  | succ k ih =>
    refine homogeneous_succ_induction (k := k)
      (fun A => g (A * X j ^ (5 - (k + 1))) = eval p A * g (X j ^ 5)) ?_ ?_ ?_ U hu
    · change g (0 * X j ^ (5 - (k + 1))) = eval p 0 * g (X j ^ 5)
      rw [zero_mul, map_zero, map_zero, zero_mul]
    · intro A B hA hB
      change g ((A + B) * X j ^ (5 - (k + 1))) = eval p (A + B) * g (X j ^ 5)
      rw [add_mul, map_add, map_add, hA, hB, add_mul]
    · intro i D hD
      change g (X i * D * X j ^ (5 - (k + 1))) = eval p (X i * D) * g (X j ^ 5)
      have h4 := hD.mul (isHomogeneous_X_pow (R := ℂ) j (5 - (k + 1)))
      rw [show k + (5 - (k + 1)) = 4 by omega] at h4
      rw [mul_assoc, he i _ h4, mul_left_comm (X j) D, ← pow_succ',
        show 5 - (k + 1) + 1 = 5 - k by omega, ih (by omega) D hD, map_mul, eval_X,
        mul_assoc]

/-- Rank one of the first contraction of a nonzero quintic forces a
single evaluation. This also identifies the two-dimensional kernel. -/
theorem rank_one_quintic {g : Functional}
    (hn : ¬ ∀ D : Polynomial, D.IsHomogeneous 5 → g D = 0)
    (hr : finrank ℂ (LinearMap.range (contraction g 1 4)) = 1) :
    ∃ p : Fin 3 → ℂ, ∃ c : ℂ, p ≠ 0 ∧ c ≠ 0 ∧
      ∀ D : Polynomial, D.IsHomogeneous 5 → g D = c * eval p D := by
  obtain ⟨j, H, hH, hj⟩ := nonzero_row hn
  let M := contraction g 1 4
  let row (i : Fin 3) : LinearMap.range M := M.rangeRestrict ⟨X i, isHomogeneous_X ℂ i⟩
  have hz : row j ≠ 0 := by
    intro h
    exact hj (LinearMap.congr_fun (congrArg Subtype.val h) (⟨H, hH⟩ : Forms 4))
  have hrow (i : Fin 3) : ∃ t : ℂ, t • row j = row i :=
    (finrank_eq_one_iff_of_nonzero' (K := ℂ) (row j) hz).mp hr (row i)
  choose p hp using hrow
  have he (i : Fin 3) (D : Polynomial) (hD : D.IsHomogeneous 4) :
      g (X i * D) = p i * g (X j * D) :=
    LinearMap.congr_fun (congrArg Subtype.val (hp i).symm) (⟨D, hD⟩ : Forms 4)
  have hpn : p ≠ 0 := by
    intro e
    have h := he j H hH
    rw [e, Pi.zero_apply, zero_mul] at h
    exact hj h
  have hall (D : Polynomial) (hD : D.IsHomogeneous 5) :
      g D = g (X j ^ 5) * eval p D := by
    have h := integrate_rows g j p he 5 le_rfl D hD
    rwa [Nat.sub_self, pow_zero, mul_one, mul_comm (eval p D)] at h
  refine ⟨p, _, hpn, ?_, hall⟩
  exact fun e => hn (fun D hD => (hall D hD).trans (by rw [e, zero_mul]))

end MiddleRank

/-- The normalized second polar with respect to a line. -/
def secondPolar (F P : Polynomial) : Polynomial →ₗ[ℂ] ℂ :=
  (pairing F).comp (LinearMap.mul ℂ Polynomial (P * P))

def middleRank (F : Polynomial) : ℕ :=
  finrank ℂ (LinearMap.range (contraction (pairing F) 3 4))

namespace MiddleRank

private def mulSquare {P : Polynomial} (hP : P.IsHomogeneous 1) :
    Forms 1 →ₗ[ℂ] Forms 3 where
  toFun L := ⟨P * P * L.val, (hP.mul hP).mul (show L.val.IsHomogeneous 1 from L.property)⟩
  map_add' L M := Subtype.ext (mul_add (P * P) L.val M.val)
  map_smul' c L := Subtype.ext (show P * P * (c • L.val) = c • (P * P * L.val) by
    rw [mul_smul_comm])

private theorem ker_cubic (F : Polynomial) (q : Forms 3) :
    q ∈ LinearMap.ker (contraction (pairing F) 3 4) ↔ Apolar F 3 q.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ⟨q.property, fun D hD => LinearMap.congr_fun h (⟨D, hD⟩ : Forms 4)⟩
  · intro h
    exact LinearMap.ext (fun D => h.2 D.val D.property)

private theorem polar_nonzero {F P : Polynomial} (hP : P.IsHomogeneous 1)
    (hp : P ≠ 0) (h₀ : ∀ D : Polynomial, Apolar F 2 D → D = 0) :
    ¬ ∀ D : Polynomial, D.IsHomogeneous 5 → secondPolar F P D = 0 :=
  fun h => mul_ne_zero hp hp (h₀ _ ⟨hP.mul hP, h⟩)

/-- Multiplication by the fixed double line identifies the two kernels. -/
theorem rank_formula {F P : Polynomial} (hP : P.IsHomogeneous 1)
    (hp : P ≠ 0)
    (hdiv : ∀ R : Polynomial, Apolar F 3 R →
      ∃ L : Polynomial, L.IsHomogeneous 1 ∧ R = P * P * L) :
    middleRank F = 7 + finrank ℂ (LinearMap.range (contraction (secondPolar F P) 1 4)) := by
  let A := contraction (pairing F) 3 4
  let B := contraction (secondPolar F P) 1 4
  let M := (mulSquare hP).comp (LinearMap.ker B).subtype
  have he (L : Forms 1) : B L = A (mulSquare hP L) := by
    apply LinearMap.ext
    intro D
    exact congrArg (pairing F) (mul_assoc (P * P) L.val D.val).symm
  have hi : Function.Injective M := by
    intro x y h
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ (mul_ne_zero hp hp)
      (congrArg Subtype.val h)))
  have hker : LinearMap.range M = LinearMap.ker A := by
    apply le_antisymm
    · rintro _ ⟨L, rfl⟩
      exact LinearMap.mem_ker.mpr ((he L.val).symm.trans (LinearMap.mem_ker.mp L.property))
    intro q hq
    obtain ⟨L, hl, e⟩ := hdiv q.val ((ker_cubic F q).mp hq)
    let l : Forms 1 := ⟨L, hl⟩
    have eq : q = mulSquare hP l := Subtype.ext e
    have hl' : l ∈ LinearMap.ker B := LinearMap.mem_ker.mpr
      ((he l).trans (by
        rw [← eq]
        exact LinearMap.mem_ker.mp hq))
    exact ⟨⟨l, hl'⟩, eq.symm⟩
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  rw [← hker, LinearMap.finrank_range_of_inj hi, finrank_forms] at ha
  rw [finrank_forms] at hb
  norm_num [Nat.choose] at ha hb
  change finrank ℂ (LinearMap.range A) = 7 + finrank ℂ (LinearMap.range B)
  omega

private theorem eight {F P : Polynomial}
    (hP : P.IsHomogeneous 1) (hp : P ≠ 0)
    (h₀ : ∀ D : Polynomial, Apolar F 2 D → D = 0)
    (hdiv : ∀ R : Polynomial, Apolar F 3 R →
      ∃ L : Polynomial, L.IsHomogeneous 1 ∧ R = P * P * L)
    (hr : middleRank F = 8) :
    ∃ p : Fin 3 → ℂ, ∃ c : ℂ, p ≠ 0 ∧ c ≠ 0 ∧
      (∀ D : Polynomial, D.IsHomogeneous 5 → secondPolar F P D = c * eval p D) ∧
      ∀ R : Polynomial, Apolar F 3 R ↔
        ∃ L : Polynomial, L.IsHomogeneous 1 ∧ eval p L = 0 ∧ R = P * P * L := by
  have h := rank_formula hP hp hdiv
  obtain ⟨p, c, hpn, hcn, he⟩ := rank_one_quintic (polar_nonzero hP hp h₀) (by omega)
  refine ⟨p, c, hpn, hcn, he, ?_⟩
  intro R
  constructor
  · intro hR
    obtain ⟨L, hL, rfl⟩ := hdiv R hR
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hpn
    change p j ≠ 0 at hj
    have ht : (X j ^ 4 : Polynomial).IsHomogeneous 4 := isHomogeneous_X_pow _ _
    have hz := hR.2 _ ht
    rw [mul_assoc] at hz
    change secondPolar F P (L * X j ^ 4) = 0 at hz
    rw [he _ (hL.mul ht), map_mul, map_pow, eval_X] at hz
    exact ⟨L, hL, (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hcn)).resolve_right
      (pow_ne_zero _ hj), rfl⟩
  rintro ⟨L, hL, hz, rfl⟩
  refine ⟨(hP.mul hP).mul hL, ?_⟩
  intro D hD
  rw [mul_assoc]
  change secondPolar F P (L * D) = 0
  rw [he _ (hL.mul hD), map_mul, hz, zero_mul, mul_zero]

end MiddleRank

/-- With no quadratic relation, a fixed doubled line in a nonzero
cubic system leaves exactly two possible middle ranks. -/
theorem repeated_middle_rank {F : Polynomial} (h : HasRepeatedCubics F) :
    middleRank F = 8 ∨ middleRank F = 9 := by
  obtain ⟨h₀, ⟨q, hq, hn⟩, P, hP, hp, hdiv⟩ := h
  have he := MiddleRank.rank_formula hP hp.ne_zero hdiv
  let A := contraction (pairing F) 3 4
  let B := contraction (secondPolar F P) 1 4
  have hk : LinearMap.ker A ≠ ⊥ := by
    intro e
    have hm : (⟨q, hq.1⟩ : Forms 3) ∈ LinearMap.ker A :=
      (MiddleRank.ker_cubic F _).mpr hq
    rw [e, Submodule.mem_bot] at hm
    exact hn (congrArg Subtype.val hm)
  have hr : LinearMap.range B ≠ ⊥ := by
    obtain ⟨j, H, hH, hj⟩ := MiddleRank.nonzero_row
      (MiddleRank.polar_nonzero hP hp.ne_zero h₀)
    intro e
    have hm := LinearMap.mem_range_self B (⟨X j, isHomogeneous_X ℂ j⟩ : Forms 1)
    rw [e, Submodule.mem_bot] at hm
    exact hj (LinearMap.congr_fun hm (⟨H, hH⟩ : Forms 4))
  have ha := A.finrank_range_add_finrank_ker
  rw [finrank_forms] at ha
  norm_num [Nat.choose] at ha
  have hk' : 1 ≤ finrank ℂ (LinearMap.ker A) := Submodule.one_le_finrank_iff.mpr hk
  have hr' : 1 ≤ finrank ℂ (LinearMap.range B) := Submodule.one_le_finrank_iff.mpr hr
  change middleRank F + _ = _ at ha
  change middleRank F = 7 + finrank ℂ (LinearMap.range B) at he
  omega

theorem repeated_eight {F : Polynomial} (h : HasRepeatedCubics F) (hr : middleRank F = 8) :
    ∃ P : Polynomial, P.IsHomogeneous 1 ∧ Prime P ∧
      ∃ p : Fin 3 → ℂ, ∃ c : ℂ, p ≠ 0 ∧ c ≠ 0 ∧
        (∀ D : Polynomial, D.IsHomogeneous 5 → secondPolar F P D = c * eval p D) ∧
        ∀ R : Polynomial, Apolar F 3 R ↔
          ∃ L : Polynomial, L.IsHomogeneous 1 ∧ eval p L = 0 ∧ R = P * P * L := by
  obtain ⟨h₀, _, P, hP, hp, hdiv⟩ := h
  exact ⟨P, hP, hp, MiddleRank.eight hP hp.ne_zero h₀ hdiv hr⟩

theorem repeated_nine {F : Polynomial} (h : HasRepeatedCubics F) (hr : middleRank F = 9) :
    ∃ P L : Polynomial, P.IsHomogeneous 1 ∧ Prime P ∧ L.IsHomogeneous 1 ∧ L ≠ 0 ∧
      Apolar F 3 (P * P * L) ∧
      ∀ R : Polynomial, Apolar F 3 R → ∃ c : ℂ, R = C c * (P * P * L) := by
  obtain ⟨_, ⟨q, hq, hn⟩, P, hP, hp, hdiv⟩ := h
  obtain ⟨L, hl, hq'⟩ := hdiv q hq
  have hl' : L ≠ 0 := fun e => hn (by rw [hq', e, mul_zero])
  refine ⟨P, L, hP, hp, hl, hl', hq' ▸ hq, ?_⟩
  let A := contraction (pairing F) 3 4
  have hdim : finrank ℂ (LinearMap.ker A) = 1 := by
    have he := A.finrank_range_add_finrank_ker
    change middleRank F + _ = _ at he
    rw [hr, finrank_forms] at he
    norm_num [Nat.choose] at he
    omega
  let v : LinearMap.ker A := ⟨⟨q, hq.1⟩, (MiddleRank.ker_cubic F _).mpr hq⟩
  have hv : v ≠ 0 := fun e => hn (congrArg (fun w : LinearMap.ker A => w.val.val) e)
  intro R hR
  let w : LinearMap.ker A := ⟨⟨R, hR.1⟩, (MiddleRank.ker_cubic F _).mpr hR⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) v hv).mp hdim w
  refine ⟨c, ?_⟩
  rw [← hq', ← MvPolynomial.smul_eq_C_mul]
  exact congrArg (fun u : LinearMap.ker A => u.val.val) hc.symm

end TernarySeptic
end
