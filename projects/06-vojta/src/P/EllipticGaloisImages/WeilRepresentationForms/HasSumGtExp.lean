module
public import P.EllipticGaloisImages.WeilRepresentationForms.MatrixZMod
public import P.EllipticGaloisImages.WeilRepresentationForms.SummableGtHasSum

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime] {hOMembership_4 hMinpolyIdentity_7 : ℕ → ℝ} {q : ℚ}

lemma valueNeZero_127 (t : ZMod p) : rootSharpMordellConjecture_3 t ≠ 0 := by
  intro h
  have := congrFun (congrFun h 1) 1
  simp [rootSharpMordellConjecture_3] at this

private lemma detEqT (t : ZMod p) : (rootSharpMordellConjecture_3 t).det = t := by
  simp [rootSharpMordellConjecture_3, Matrix.det_fin_two]

private lemma zModEqMul (k t : ZMod p) : zMod_12 (k • rootSharpMordellConjecture_3 t) (rootSharpMordellConjecture_3 t) = 2 * k * t := by
  rw [zMod_12, Matrix.trace_fin_two]
  simp [rootSharpMordellConjecture_3, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma zModNeZero_15 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0)
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hX : X ≠ 0) (hk : ∃ k : ZMod p, X = k • rootSharpMordellConjecture_3 t) :
    zMod_12 X (rootSharpMordellConjecture_3 t) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hk
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    exact hX (zero_smul _ _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  rw [zModEqMul]
  exact mul_ne_zero (mul_ne_zero h2 hk0Impl) ht

private lemma kEqZero {t k : ZMod p} (ht : t ≠ 0)
    (h : (k • rootSharpMordellConjecture_3 t).det = 0) : k = 0 := by
  rw [Matrix.det_smul, detEqT, Fintype.card_fin] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h).resolve_right ht)

private lemma addIdentity_346 {i n : ℕ} (h : i / 3 = n) : corollariesInProof_32 i = n + 1 := by
  unfold corollariesInProof_32
  omega

private lemma hkAbsurdEq (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i j : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (hi : DepthCondition (rootSharpMordellConjecture_3 t) i X)
    (hj : DepthCondition (rootSharpMordellConjecture_3 t) j X) : i % 3 = j % 3 := by
  obtain ⟨-, hi⟩ := hi
  obtain ⟨-, hj⟩ := hj
  rcases hi with ⟨hDivXIdentity, hX, hPrimrecSuccEqZero_3⟩ | ⟨hDivXIdentity, hX, hk⟩ | ⟨hDivXIdentity, hX⟩ <;>
  rcases hj with ⟨hj3Impl, hY, hYSubsetMulAction⟩ | ⟨hj3Impl, hY, hk'⟩ | ⟨hj3Impl, hY⟩ <;>
  first
  | omega
  | exact absurd hPrimrecSuccEqZero_3 (zModNeZero_15 hp ht hX hk')
  | exact absurd hYSubsetMulAction (zModNeZero_15 hp ht hY hk)
  | exact absurd hY hX
  | exact absurd hX hY

private lemma elimEqExp_3 (hp : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) {i : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : DepthCondition (rootSharpMordellConjecture_3 t) i X) :
    elimInProof_43 hOMembership_4 hMinpolyIdentity_7 (rootSharpMordellConjecture_3 t) X (corollariesInProof_32 i) = expInProof_34 hOMembership_4 hMinpolyIdentity_7 i := by
  obtain ⟨-, h⟩ := h
  unfold elimInProof_43 expInProof_34
  rcases h with ⟨hi, hX, hPrimrecSuccEqZero_3⟩ | ⟨hi, hX, hk⟩ | ⟨hi, rfl⟩
  · have hk : ¬ ∃ k : ZMod p, X = k • rootSharpMordellConjecture_3 t := fun hk => zModNeZero_15 hp ht hX hk hPrimrecSuccEqZero_3
    rw [ite_eq_left hPrimrecSuccEqZero_3, ite_eq_right hk, ite_eq_right (by omega), ite_eq_left hi]
  · rw [ite_eq_right (zModNeZero_15 hp ht hX hk), ite_eq_left hk, ite_eq_left hi, ite_eq_right (by omega)]
  · have hk : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • rootSharpMordellConjecture_3 t :=
      ⟨0, (zero_smul _ _).symm⟩
    have hPrimrecSuccEqZero_3 : zMod_12 (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) (rootSharpMordellConjecture_3 t) = 0 := by simp [zMod_12]
    rw [ite_eq_left hPrimrecSuccEqZero_3, ite_eq_left hk, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma lamEqZero_2 {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}
    (hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) {m : ℕ}
    {X : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : (m : ZMod p) ≠ X.det) :
    lam (Finsupp.single (m, X) 1) = 0 :=
  hlam _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))

theorem hasSumGtExp (hp : p ≠ 2)
    (hSpanGtWithLp : ∀ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) →
      ∃ G, ZModDetCondition_3 G (matrixInlIdentity lam))
    {t : ZMod p} (ht : t ≠ 0) (hw : MvPolynomialAevalCondition_4 (rootSharpMordellConjecture_3 t) hOMembership_4 hMinpolyIdentity_7) (hO : hOMembership_4 0 = 1) (hq : hMinpolyIdentity_7 0 = q)
    (f : Module.Dual ℚ (MatrixZModCarrier p)) :
    HasSum (fun i => expInProof_34 hOMembership_4 hMinpolyIdentity_7 i *
        (f (Submodule.Quotient.mk (matrixZMod_11 (rootSharpMordellConjecture_3 t) i)) : ℝ))
      (-(f (Submodule.Quotient.mk (matrixZMod_10 q (rootSharpMordellConjecture_3 t))) : ℝ)) := by
  classical
  obtain ⟨lam, hLamIdentity_16⟩ : ∃ lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ,
      ∀ P, lam P = f (Submodule.Quotient.mk P) :=
    ⟨f ∘ₗ (submoduleMatrix_26 p ⊔ submoduleMatrix_27 p).mkQ, fun _ => rfl⟩
  have hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0 := fun P hP => by
    rw [hLamIdentity_16, (Submodule.Quotient.mk_eq_zero (submoduleMatrix_26 p ⊔ submoduleMatrix_27 p)).mpr hP, map_zero]
  obtain ⟨G, hG⟩ := hSpanGtWithLp lam hlam
  have hrel := hw G _ hG
  let a : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℝ := fun gMemIdeal =>
    elimInProof_43 hOMembership_4 hMinpolyIdentity_7 (rootSharpMordellConjecture_3 t) gMemIdeal.2 gMemIdeal.1 * (lam (Finsupp.single gMemIdeal 1) : ℝ)
  have ha : HasSum a 0 := by
    rw [← Complex.hasSum_ofReal]
    convert hrel using 1
    · funext gMemIdeal
      simp [a, matrixInlIdentity]
  have hb : HasSum (fun gMemIdeal : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if gMemIdeal.1 = 0 then a gMemIdeal else 0)
      (∑ X, a (0, X)) := by
    have hfin : HasSum (fun gMemIdeal : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if gMemIdeal.1 = 0 then a gMemIdeal else 0)
        (∑ gMemIdeal ∈ {0} ×ˢ (Finset.univ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
          if gMemIdeal.1 = 0 then a gMemIdeal else 0) := by
      refine hasSum_sum_of_ne_finset_zero fun gMemIdeal realInProof_58 => ?_
      obtain ⟨m, X⟩ := gMemIdeal
      have hm : m ≠ 0 := by
        rintro rfl
        simp at realInProof_58
      simp [hm]
    convert hfin using 1
    rw [Finset.sum_product, Finset.sum_singleton]
    simp
  have ha' : HasSum (fun gMemIdeal : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if gMemIdeal.1 = 0 then 0 else a gMemIdeal)
      (0 - ∑ X, a (0, X)) := by
    convert ha.sub hb using 1
    funext gMemIdeal
    split_ifs <;> simp
  let S : Set (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p)) := {q | DepthCondition (rootSharpMordellConjecture_3 t) q.1 q.2}
  let e : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) :=
    fun q => (corollariesInProof_32 q.1, q.2)
  have hinj : Function.Injective (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))) := by
    rintro ⟨⟨i, X⟩, hi⟩ ⟨⟨j, Y⟩, hj⟩ h
    simp only [Function.comp_apply, e, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h3 := hkAbsurdEq hp ht hi hj
    unfold corollariesInProof_32 at h1
    have hij : i = j := by omega
    subst hij
    rfl
  have hrange : ∀ x ∉ Set.range (e ∘ ((↑) : S → ℕ × Matrix (Fin 2) (Fin 2) (ZMod p))),
      (fun gMemIdeal : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) => if gMemIdeal.1 = 0 then 0 else a gMemIdeal) x = 0 := by
    rintro ⟨m, X⟩ hx
    dsimp only
    split_ifs with hm
    · rfl
    by_contra hNeInProof
    apply hx
    have hdetImpl : X.det = (m : ZMod p) := by
      by_contra hd
      apply hNeInProof
      simp [a, lamEqZero_2 hlam (Ne.symm hd)]
    have hw : zMod_12 X (rootSharpMordellConjecture_3 t) = 0 ∨ ∃ k : ZMod p, X = k • rootSharpMordellConjecture_3 t := by
      by_contra hw
      rw [not_or] at hw
      apply hNeInProof
      simp only [a, elimInProof_43, ite_eq_right hw.1, ite_eq_right hw.2]
      simp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hsub : ∀ s < 3, corollariesInProof_32 (3 * n + s) = n + 1 := fun s hs =>
      addIdentity_346 (by omega)
    by_cases hClosedBallMembership : X = 0
    · refine ⟨⟨(3 * n + 2, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 2 (by norm_num), hdetImpl], Or.inr (Or.inr ⟨by omega, hClosedBallMembership⟩)⟩
      · simp only [Function.comp_apply, e, hsub 2 (by norm_num)]
    rcases hw with hPrimrecSuccEqZero_3 | hk
    · refine ⟨⟨(3 * n + 0, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 0 (by norm_num), hdetImpl], Or.inl ⟨by omega, hClosedBallMembership, hPrimrecSuccEqZero_3⟩⟩
      · simp only [Function.comp_apply, e, hsub 0 (by norm_num)]
    · refine ⟨⟨(3 * n + 1, X), ?_⟩, ?_⟩
      · exact ⟨by rw [hsub 1 (by norm_num), hdetImpl], Or.inr (Or.inl ⟨by omega, hClosedBallMembership, hk⟩)⟩
      · simp only [Function.comp_apply, e, hsub 1 (by norm_num)]
  have hc : HasSum (S.indicator ((fun gMemIdeal : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
      if gMemIdeal.1 = 0 then 0 else a gMemIdeal) ∘ e)) (0 - ∑ X, a (0, X)) := by
    rw [← hasSum_subtype_iff_indicator]
    exact (hinj.hasSum_iff hrange).mpr ha'
  have hSLeUniv := hc.prod_fiberwise fun i => hasSum_fintype _
  convert hSLeUniv using 1
  · funext i
    rw [← hLamIdentity_16]
    simp only [matrixZMod_11, map_sum, Rat.cast_sum, Finset.mul_sum, Finset.sum_filter, apply_ite lam,
      map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [Set.indicator_apply, Function.comp_apply, S, e, Set.mem_ofPred_eq]
    split_ifs with hX hm
    · simp [corollariesInProof_32] at hm
    · simp only [a]
      rw [elimEqExp_3 hp ht hX]
    · rfl
  · rw [← hLamIdentity_16, zero_sub, neg_inj]
    simp only [matrixZMod_10, map_add, map_sum, Rat.cast_add, Rat.cast_sum, Finset.sum_filter,
      apply_ite lam, map_zero, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, map_smul, smul_eq_mul,
      Rat.cast_mul]
    have h0 : (q : ℝ) * ((lam (Finsupp.single (0, 0) 1) : ℚ) : ℝ) =
        ∑ X : Matrix (Fin 2) (Fin 2) (ZMod p),
          if X = 0 then (q : ℝ) * ((lam (Finsupp.single (0, X) 1) : ℚ) : ℝ) else 0 := by
      simp
    rw [h0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [a]
    by_cases hd : X.det = 0
    · have hmul : (∃ k : ZMod p, X = k • rootSharpMordellConjecture_3 t) ↔ X = 0 := by
        constructor
        · rintro ⟨k, rfl⟩
          rw [kEqZero ht hd, zero_smul]
        · intro h
          exact ⟨0, by rw [h, zero_smul]⟩
      simp only [elimInProof_43, hmul, hd, true_and, hO, hq]
      split_ifs <;> ring
    · have hl : lam (Finsupp.single (0, X) 1) = 0 :=
        lamEqZero_2 hlam (by rw [Nat.cast_zero]; exact Ne.symm hd)
      have hX : X ≠ 0 := by
        rintro rfl
        simp at hd
      simp [hl, hd, hX]

end Corollaries
