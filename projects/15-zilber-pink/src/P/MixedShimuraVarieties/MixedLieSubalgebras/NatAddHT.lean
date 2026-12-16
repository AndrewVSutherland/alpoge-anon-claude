import P.MixedShimuraVarieties.MixedLieSubalgebras.EsToR

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Matrix Complex SiegelModularVarieties

variable {g r M : ℕ}

theorem morGt_3 {T T' : Pt (g + r)} (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r) (h : IdealIndRenameBindData (co M T) (co M T'))
    (o : Ox r) : IdealIndRenameBindData (ringHomBound M (rankLeMinpoly T) (morGt T *ᵥ finsuppAntidiagIffDegree o)) (ringHomBound M (rankLeMinpoly T') (morGt T' *ᵥ finsuppAntidiagIffDegree o)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s * ex (fderivGt (ssImpl T) o / 2) / ex (fderivGt (ssImpl T') o / 2), div_ne_zero (mul_ne_zero hs (valueNeZero _)) (valueNeZero _),
    funext fun c => ?_⟩
  have := congrFun e (o, c)
  rw [Pi.smul_apply, morGtIdentity hT, morGtIdentity hT', smul_eq_mul] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (valueNeZero _), this]
  ring

theorem spanBoundIdentity_8 {T T' : Pt (g + r)} (hT : T ∈ detEqUniv g r) (hT' : T' ∈ detEqUniv g r) {s : ℂ}
    (e : co M T' = s • co M T) : spanBound M (rankLeMinpoly T') = s • spanBound M (rankLeMinpoly T) := funext fun c => by
  rw [Pi.smul_apply, ← spanBoundIdentity hT.1, ← spanBoundIdentity hT'.1, e]; rfl

theorem cardIdentity_208 {τ τ' : Pt g} (h : IdealIndRenameBindData (spanBound M τ) (spanBound M τ')) (a : idealMvPowerSeries_2 g → ℤ) :
    IdealIndRenameBindData (ringHomBound M τ (cardIdentity_2 a)) (ringHomBound M τ' (cardIdentity_2 a)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, hs, funext fun c => ?_⟩
  rw [Pi.smul_apply, ← zero_add (cardIdentity_2 a), cardIdentityEqSubringIdentity, cardIdentityEqSubringIdentity, valueEqZero_123, valueEqZero_123, e, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem isSymmOneSmulMem (g : ℕ) : (I • 1 : Pt g) ∈ pNeEval g := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have : (I • 1 : Pt g).map im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this]; exact PosDef.one

theorem aEqN {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩

namespace RealDepData
variable (X : RealDepData) {c₀ : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}
include X

theorem idealIdentity_2 (hG : ValuationCondition g M c₀ 𝒯) (γ : submoduleAddSubmonoid (g + r)) (hγ : γ ∈ subgroupInProof_5 g r M) :
    (CoreCondition (2 * M) (coeffMembership γ.1) 1 ∨ r = 0 ∧ CoreCondition (2 * M) (coeffMembership γ.1) (-1)) ∧
      ∀ i j, (M : ℤ) ∣ γ.1 (e3Impl g r (.inl i)) (.inr (Fin.natAdd g j)) := by
  obtain ⟨h, hp⟩ := (X.subgroupIffBaseVar γ).1 hγ
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.prodEqMul g r).2.2.1 γ h
  have hn : ∀ τ ∈ pNeEval g, IdealIndRenameBindData (spanBound M τ) (spanBound M (arithmeticActionImpl γ₀.1 τ)) := fun τ hτ => by
    obtain ⟨t1, t2, -⟩ := (X.maxLeMaxRightMap g r).2.1 τ hτ 0 0 isSymm_zero
    obtain ⟨s, hs, mvPolynomialSubring⟩ := hp _ t1
    have := spanBoundIdentity_8 t1 (X.arithmeticActionMembership h t1) mvPolynomialSubring
    rw [(X.arithmeticActionIdentity_69 h e t1).1, t2] at this
    exact ⟨s, hs, this⟩
  have key : ∀ (j : Fin r) (a : idealMvPowerSeries_2 g → ℤ) i, (M : ℤ) ∣ (γ₀.1 *ᵥ a) i + b i j - a i := fun j a i => by
    obtain ⟨t1, t2, t3Impl, -⟩ := (X.maxLeMaxRightMap g r).2.1 _ (isSymmOneSmulMem g) (Matrix.of fun i _ => cardIdentity_2 a i) 0 isSymm_zero
    have h1 := morGt_3 t1 (X.arithmeticActionMembership h t1) (hp _ t1) (ringHomEqSupport j)
    rw [(X.arithmeticActionIdentity_69 h e t1).1, (X.arithmeticActionIdentity_69 h e t1).2.1, t2, t3Impl, singleIdentity_96, mulVec_single_one, mulVec_single_one] at h1
    obtain ⟨l, hl⟩ := (X.hf g M hG.maxIdentity.1 (dvd_trans ⟨2, rfl⟩ hG.maxIdentity.2.1) _ (X.arithmeticActionMembership_12 γ₀ (isSymmOneSmulMem g))).2.1 _ _
      (mulNeZeroSmulSmul (invNeZeroSmulSmul (cardIdentity_208 (hn _ (isSymmOneSmulMem g)) a)) h1)
    have h2 : (toR (derivationInProof γ₀.1) *ᵥ cardIdentity_2 a) i + ((b i j : ℚ) : ℝ) = a i + M * l i := congrFun hl i
    rw [show toR (derivationInProof γ₀.1) *ᵥ cardIdentity_2 a = _ from (cardIdentityEqMatrix γ₀.1 _).symm, cardIdentity_2, Rat.cast_intCast] at h2
    have h3 : (γ₀.1 *ᵥ a) i + b i j = a i + M * l i := by exact_mod_cast h2
    exact ⟨l i, by linarith⟩
  have hb : ∀ i j, (M : ℤ) ∣ b i j := fun i j => by simpa using key j 0 i
  refine ⟨?_, fun i j => ?_⟩
  · rw [← e0]
    rcases hG.base.idealIdentity_2 γ₀ (((X.a2 g M 𝒯 hG.maxIdentity).1 γ₀).2 hn) with h1 | h1
    · exact .inl h1
    rcases r.eq_zero_or_pos with h0 | h0
    · exact .inr ⟨h0, h1⟩
    refine .inl fun i _ => False.elim ?_
    have h4 : (4 : ℤ) ∣ M := by exact_mod_cast hG.maxIdentity.2.1
    have h5 := h4.trans (key ⟨0, h0⟩ (Pi.single i 1) i)
    have h6Impl := h4.trans (hb i ⟨0, h0⟩)
    have h7 := (h4.trans (by push_cast; exact dvd_mul_left _ _)).trans (h1 i i)
    simp only [mulVec_single_one, col_apply, Pi.single_eq_same, Matrix.sub_apply, Matrix.neg_apply, one_apply_eq]
      at h5 h7
    omega
  · have h1 : ((γ.1 (e3Impl g r (.inl i)) (.inr (Fin.natAdd g j)) : ℤ) : ℚ) = b i j :=
      (congrFun (congrFun e _) _).trans (mulMembershipIdentity _ _ _ i j)
    rw [Int.cast_injective h1]
    exact hb i j

theorem totalDegreeEqAeval_2 (hG : ValuationCondition g M c₀ 𝒯) (T : Pt (g + r)) (hT : T ∈ detEqUniv g r) (T' : Pt (g + r)) (hT' : T' ∈ detEqUniv g r)
    (hp : IdealIndRenameBindData (co M T) (co M T')) : ∃ γ ∈ subgroupInProof_5 g r M, T' = arithmeticActionImpl γ.1 T := by
  have hM := hG.maxIdentity.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.maxIdentity.2.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨κ, hκ, hCardEquiv⟩ := id hp
  have en := spanBoundIdentity_8 hT hT' hCardEquiv
  obtain ⟨γ₀, hc, hn, etaleLam⟩ : ∃ γ₀ : submoduleAddSubmonoid g, CoreCondition (2 * M) γ₀.1 1 ∧ (∀ τ ∈ pNeEval g, IdealIndRenameBindData (spanBound M τ) (spanBound M (arithmeticActionImpl γ₀.1 τ))) ∧
      rankLeMinpoly T' = arithmeticActionImpl γ₀.1 (rankLeMinpoly T) := by
    obtain ⟨γ₀, h0, etaleLam⟩ := hG.base.sep (rankLeMinpoly T) hT.2 (rankLeMinpoly T') hT'.2 ⟨κ, hκ, en⟩
    have hn := ((X.a2 g M 𝒯 hG.maxIdentity).1 γ₀).1 h0
    rcases hG.base.idealIdentity_2 γ₀ h0 with h1 | h1
    · exact ⟨γ₀, h1, hn, etaleLam⟩
    have ha : ∀ τ ∈ pNeEval g, arithmeticActionImpl (-γ₀.1) τ = arithmeticActionImpl γ₀.1 τ := fun τ hτ => by
      have e : derivationInProof (-γ₀.1) = -1 * derivationInProof γ₀.1 := by ext i j; simp [derivationInProof]
      rw [(X.l2Impl g).1, (X.l2Impl g).1, e, (((X.l2Impl g).2.2.2 _ ((X.l2Impl g).2.1 γ₀).1).2 τ hτ).2.2 _
        (SymplecticGroup.neg_mem (one_mem _)), ((X.l2Impl g).2.2.1 _).2]
    refine ⟨⟨-γ₀.1, SymplecticGroup.neg_mem γ₀.2⟩, fun i j => ?_, fun τ hτ => (ha τ hτ).symm ▸ hn τ hτ,
      etaleLam.trans (ha _ hT.2).symm⟩
    rw [show (-γ₀.1 - 1) i j = -((γ₀.1 - -1) i j) by simp [sub_eq_add_neg, add_comm]]
    exact (h1 i j).neg_right
  have hfsImpl := arithmeticActionIdentity_87 X.law X.hf hM hG.maxIdentity.2.1 hc (τ := rankLeMinpoly T) hT.2 (etaleLam ▸ en)
  choose l hl using fun j => (X.hf g M hM h2 _ (X.arithmeticActionMembership_12 γ₀ (τ := rankLeMinpoly T) hT.2)).2.1 _ _
    (mulNeZeroSmulSmul (invNeZeroSmulSmul ⟨κ, hκ, hfsImpl _⟩) (etaleLam ▸ morGt_3 hT hT' hp (ringHomEqSupport j)))
  obtain ⟨B, hB⟩ : ∃ B : subringInProof_9 g r ℤ, morGt T' = toR (derivationInProof γ₀.1) * morGt T + matrixInProof_4 (((M : ℤ) • B).map Int.cast) :=
    ⟨Matrix.of fun i j => l j i, Matrix.ext fun i j => by
      have := congrFun (hl j) i
      rw [mulVec_mulVec, singleIdentity_96, mulVec_single_one, mulVec_single_one] at this
      simpa [matrixInProof_4] using this⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ssImpl T' - ssImpl T -
    matrixInProof_12 ((2 : ℝ)⁻¹ • bkImpl (matrixInProof_4 (((M : ℤ) • B).map Int.cast)) (toR (derivationInProof γ₀.1) * morGt T)) := ⟨_, rfl⟩
  have DsImpl : D.IsSymm := hD ▸ (((X.maxLeMaxRightMap g r).1 T' hT').2.1.sub ((X.maxLeMaxRightMap g r).1 T hT).2.1).sub
    (IsSymm.map (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _) ofReal)
  obtain ⟨γ, h, c, e, hx⟩ := (X.prodEqMul g r).2.2.2 γ₀ ((M : ℤ) • B) (-D.map re) (DsImpl.map _).neg
  obtain ⟨k, hk⟩ := h2
  have hcoImpl : ∀ S ∈ detEqUniv g r, ∀ t : ℂ, spanBound M (arithmeticActionImpl γ₀.1 (rankLeMinpoly S)) = t • spanBound M (rankLeMinpoly S) → ∀ o i,
      co M (arithmeticActionImpl γ.1 S) (o, i) = ex (fderivGt (matrixInProof_12 (matrixInProof_4 c)) o / 2) * (t * co M S (o, i)) := fun S hS t ht o i => by
    have e1 : mulEqSubmonoid (((M : ℤ) • B) *ᵥ evalIff_4 o) = M * M * mulEqSubmonoid (B *ᵥ evalIff_4 o) := by
      simp only [smul_mulVec, mulEqSubmonoid, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : aevalMembership (((M : ℤ) • B) *ᵥ evalIff_4 o) (ixImpl i) = M * aevalMembership (B *ᵥ evalIff_4 o) (ixImpl i) := by
      rw [smul_mulVec]; exact smul_dotProduct _ _ _
    have e3Impl : (((M * M * mulEqSubmonoid (B *ᵥ evalIff_4 o) : ℤ) : ℂ) / 2 + ((M * aevalMembership (B *ᵥ evalIff_4 o) (ixImpl i) : ℤ) : ℂ) / M) =
        ((k * M * mulEqSubmonoid (B *ᵥ evalIff_4 o) + aevalMembership (B *ᵥ evalIff_4 o) (ixImpl i) : ℤ) : ℂ) := by
      have : (M : ℂ) = 2 * k := by exact_mod_cast hk
      push_cast
      rw [mul_div_cancel_left₀ _ hM']
      linear_combination ((M : ℂ) * mulEqSubmonoid (B *ᵥ evalIff_4 o) / 2) * this
    rw [X.arithmeticActionEqEvalIff h e hS, arithmeticActionIdentity_87 X.law X.hf hM hG.maxIdentity.2.1 hc (τ := rankLeMinpoly S) hS.2 ht, e1, e2, e3Impl, addEqMul, mulEqPow, one_mul,
      morGtIdentity hS, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p1, p2, p3Impl⟩ := X.arithmeticActionIdentity_69 h e hT
  have primrecGtPair : ssImpl (arithmeticActionImpl γ.1 T) + D = matrixInProof_12 (matrixInProof_4 c) + ssImpl T' := by
    rw [p3Impl, hD]
    ext i j
    simp only [matrixInProof_12, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, ofReal_add]
    ring
  have hq : ∀ o, ex (fderivGt D o / 2) = 1 := fun o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hM ⟨k, hk⟩ (rankLeMinpoly T') hT'.2).1 (morGt T' *ᵥ finsuppAntidiagIffDegree o))
    have h1 := hcoImpl T hT κ (etaleLam ▸ en) o i
    rw [show κ * co M T (o, i) = co M T' (o, i) from (congrFun hCardEquiv _).symm, morGtIdentity (X.arithmeticActionMembership h hT), morGtIdentity hT', p1, p2,
      ← etaleLam, ← hB, mul_left_comm, ← addEqMul, ← add_div, ← fderivGtIdentity, ← primrecGtPair, fderivGtIdentity, add_div, addEqMul, ← mul_assoc] at h1
    exact (mul_eq_left₀ (mul_ne_zero hi (valueNeZero _))).1 h1.symm
  have hComputableGt : matrixInProof_12 (matrixInProof_4 c) = D := Matrix.ext fun i j => by
    choose n hn using fun o => aEqN (hq o)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, D i j = a := by
      rcases existsIsRelPrimePderiv DsImpl i j with h1 | ⟨o, h1⟩
      · exact ⟨2 * n (ringHomEqSupport i), by push_cast; linear_combination h1 + 2 * hn (ringHomEqSupport i)⟩
      · exact ⟨n o - n (ringHomEqSupport i) - n (ringHomEqSupport j), by
          push_cast; linear_combination (1 / 2 : ℂ) * h1 + hn o - hn (ringHomEqSupport i) - hn (ringHomEqSupport j)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, c i j = a' := by
      have h1 : ((γ.1 (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j))) : ℤ) : ℚ) = _ :=
        (congrFun (congrFun e _) _).trans (mulMembershipEqMul _ _ _ i j)
      have h3 : (((M : ℤ) • B).map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * ((M : ℤ) • B).map Int.cast =
          (((M : ℤ) • B)ᵀ * J (Fin g) ℤ * ((M : ℤ) • B)).map (Int.castRingHom ℚ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 2
        ext (i | i) (j | j) <;> simp [J, one_apply]
      replace h1 := h1.trans (congrArg (fun A : subalgebraInProof_3 r ℚ => c i j - 2⁻¹ * A i j) h3)
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.map_apply, Matrix.smul_apply] at h1
      generalize (Bᵀ * J (Fin g) ℤ * ((M : ℤ) • B)) i j = w at h1
      have h4 : (M : ℚ) = 2 * k := by exact_mod_cast hk
      refine ⟨γ.1 (e3Impl g r (.inr (.inl i))) (e3Impl g r (.inr (.inr j))) + k * w, ?_⟩
      simp only [smul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_add] at h1 ⊢
      rw [h1, h4]; ring
    have h5 := abs_le.1 (hx i j)
    simp only [Matrix.neg_apply, Matrix.map_apply, ha, ha', intCast_re, Rat.cast_intCast] at h5
    have h6Impl : a' < a + 1 := by exact_mod_cast (by linarith [h5.2] : (a' : ℝ) < a + 1)
    have h7 : a < a' + 1 := by exact_mod_cast (by linarith [h5.1] : (a : ℝ) < a' + 1)
    simp only [matrixInProof_12, matrixInProof_4, Matrix.map_apply, ha, ha', Rat.cast_intCast, ofReal_intCast]
    rw [show a' = a by omega]
  rw [hComputableGt] at hcoImpl primrecGtPair
  refine ⟨γ, (X.subgroupIffBaseVar γ).2 ⟨h, fun S hS => ?_⟩, ?_⟩
  · obtain ⟨t, ht, e'⟩ := hn (rankLeMinpoly S) hS.2
    exact ⟨t, ht, funext fun ⟨o, i⟩ => by rw [hcoImpl S hS t e', hq, one_mul]; rfl⟩
  · rw [← ((X.maxLeMaxRightMap g r).1 T' hT').1, ← ((X.maxLeMaxRightMap g r).1 _ (X.arithmeticActionMembership h hT)).1, p1, p2, ← etaleLam, ← hB,
      add_right_cancel (primrecGtPair.trans (add_comm _ _))]

theorem imm (hG : ValuationCondition g M c₀ 𝒯) (T : Pt (g + r)) (hT : T ∈ detEqUniv g r) (Δ : Pt (g + r)) (s : ℂ) (hΔ : Δ.IsSymm)
    (hd : ∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) : Δ = 0 := by
  have hF := X.hf g M hG.maxIdentity.1 (dvd_trans ⟨2, rfl⟩ hG.maxIdentity.2.1) (rankLeMinpoly T) hT.2
  have hs : ∀ t : ℂ, (T + t • Δ).IsSymm := fun t => hT.1.add (hΔ.smul t)
  have t1 : ∀ t : ℂ, rankLeMinpoly (T + t • Δ) = rankLeMinpoly T + t • rankLeMinpoly Δ := fun _ => rfl
  have t2 : ∀ t : ℂ, zzImpl (T + t • Δ) = zzImpl T + t • zzImpl Δ := fun _ => rfl
  have t3Impl : ∀ t : ℂ, (T + t • Δ).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + t • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) := fun _ => rfl
  have h0 : ∀ c, deriv (fun t : ℂ => spanBound M (rankLeMinpoly T + t • rankLeMinpoly Δ) c) 0 = s * spanBound M (rankLeMinpoly T) c := fun c => by
    simpa only [spanBoundIdentity (hs _), spanBoundIdentity hT.1, t1] using hd (none, c)
  have h1 : rankLeMinpoly Δ = 0 := hG.base.imm (rankLeMinpoly T) hT.2 _ s (hΔ.submatrix _) h0
  obtain rfl : s = 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.maxIdentity).2.2.2.1 (rankLeMinpoly T) hT.2)
    have := h0 c
    simp only [h1, smul_zero, add_zero, deriv_const] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hc
  have h2 : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) 0 0 := fun k => by
    have d0 : DifferentiableAt ℂ (fun (t : ℂ) i j => T i j + t * Δ i j) 0 := by fun_prop
    have d1 := DifferentiableAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => linearIndependentEqInl (Matrix.of T') (elimAddCases_2 k)) 0
      (by simpa only [zero_mul, add_zero] using (((X.b1Impl g r).1 T hT).2.2.1 (elimAddCases_2 k)).differentiableAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => co M (T + t • Δ) k) 0 := by
      simp only [addCasesInlIdentityEq]; exact d1
    have := d2.hasDerivAt
    rwa [hd, zero_mul] at this
  generalize hW : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W at t3Impl
  have h3 : ∀ (t : ℂ) o (c : toLexInProof g M), co M (T + t • Δ) (o, c) = wittVector_6 (rankLeMinpoly T) (fun i => ((c i : ℕ) : ℝ) / M)
      (zzImpl T *ᵥ fderivEqZero (finsuppAntidiagIffDegree o) + t • zzImpl Δ *ᵥ fderivEqZero (finsuppAntidiagIffDegree o)) *
        ex ((fderivGt W o + t * fderivGt (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o) / 2) := fun t o c => by
    rw [wittVectorIdentity_135 (hs t), t1, t2, t3Impl, h1, smul_zero, add_zero, inlIdentityEqCardIdentity, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul]
    rfl
  have h4 : ∀ o, zzImpl Δ *ᵥ fderivEqZero (finsuppAntidiagIffDegree o) = 0 := fun o => by
    obtain ⟨η, hη⟩ := zIdentity_36 (τ := rankLeMinpoly T) hT.2 (zzImpl Δ *ᵥ fderivEqZero (finsuppAntidiagIffDegree o))
    obtain ⟨y, hy⟩ := zIdentity_36 (τ := rankLeMinpoly T) hT.2 (zzImpl T *ᵥ fderivEqZero (finsuppAntidiagIffDegree o))
    generalize fderivGt (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) = q at h3
    let G : ℂ → ℂ := fun t => ex (-((coeffIdentity_3 y + t • coeffIdentity_3 η) ⬝ᵥ (finSumFinEquivInProof (rankLeMinpoly T) y + t • finSumFinEquivInProof (rankLeMinpoly T) η)) / 2 -
      (fderivGt W o + t * q o) / 2)
    have instLogDetMax : DifferentiableAt ℂ G 0 := by unfold G ex dotProduct; fun_prop
    have e : ∀ (t : ℝ) c, ringHomBound M (rankLeMinpoly T) (y + t • η) c = G t * co M (T + (t : ℂ) • Δ) (o, c) := fun t c => by
      rw [h3, ringHomBound, iioIdentity (τ := rankLeMinpoly T) hT.2.1, coeffIdentityIdentity_2, coeffIdentityIdentity, addIdentity_343, mulVecSmulSmulSubEq, ← hy, ← hη, mul_left_comm, ← addEqMul,
        sub_add_cancel, mul_comm]
    have := hF.2.2.1 y η (deriv G 0 / G 0) fun c => by
      have d := (instLogDetMax.hasDerivAt.mul (h2 (o, c))).comp_ofReal (z := 0)
      have e0 := e 0 c
      rw [zero_smul, add_zero, ofReal_zero] at e0
      simp only [e]
      rw [e0, ← mul_assoc, div_mul_cancel₀ _ (show G 0 ≠ 0 from valueNeZero _)]
      rw [mul_zero, add_zero] at d
      exact d
    rw [← hη, this, ← zero_smul ℝ (0 : idealMvPowerSeries_2 g → ℝ), mulVecSmulSmulSubEq, ofReal_zero, zero_smul]
  have h5 : ∀ o, fderivGt (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = 0 := fun o => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hF.1 (morGt T *ᵥ finsuppAntidiagIffDegree o))
    rw [ringHomBound, iioIdentity (τ := rankLeMinpoly T) hT.2.1, morGtIdentity_16 hT] at hc
    have d := h2 (o, c)
    simp only [h3, h4, smul_zero, add_zero] at d
    generalize fderivGt (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = q at d ⊢
    have d1 := ((((((hasDerivAt_id (0 : ℂ)).mul_const q).const_add (fderivGt W o)).div_const 2).const_mul
      (2 * Real.pi * I)).cexp).const_mul (wittVector_6 (rankLeMinpoly T) (fun i => ((c i : ℕ) : ℝ) / M) (zzImpl T *ᵥ fderivEqZero (finsuppAntidiagIffDegree o)))
    have d2 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 (d1.unique d)).resolve_left
      (right_ne_zero_of_mul hc))).resolve_left (exp_ne_zero _))).resolve_left two_pi_I_ne_zero
    linear_combination 2 * d2
  have h6Impl : ∀ i j, Δ (Fin.castAdd r i) (Fin.natAdd g j) = 0 := fun i j => by
    have := congrFun (h4 (ringHomEqSupport j)) i
    rwa [singleIdentity_71, mulVec_single_one] at this
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · exact congrFun (congrFun h1 i) j
  · exact h6Impl i j
  · exact (hΔ.apply _ _).trans (h6Impl j i)
  · rcases existsIsRelPrimePderiv (hΔ.submatrix (Fin.natAdd g)) i j with h | ⟨o, h⟩
    · exact h.trans (h5 _)
    · rw [h5, h5, h5, sub_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left two_ne_zero

end RealDepData

end OptimalSubvarieties.B
