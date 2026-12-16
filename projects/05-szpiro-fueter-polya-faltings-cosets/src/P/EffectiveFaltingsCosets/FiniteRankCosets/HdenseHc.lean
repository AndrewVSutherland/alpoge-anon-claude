module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_25
open MvPolynomial

section Endomorphism
variable {W : Type} [AddCommGroup W] (H : AddSubgroup W) {g : Module.End ℤ W}

theorem powMemR_2 (hg : ∀ h ∈ H, g h ∈ H) (n : ℕ) {h : W} (hh : h ∈ H) : (g ^ n) h ∈ H := by
  induction n with
  | zero => simpa using hh
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hg _ ih

theorem polynomialMemH (hg : ∀ h ∈ H, g h ∈ H) (p : Polynomial ℤ) {h : W} (hh : h ∈ H) :
    Polynomial.aeval g p h ∈ H := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact H.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact H.zsmul_mem (powMemR_2 H hg n hh) a

theorem powEqZ_3 {x : W} (h : g x = x) (n : ℕ) : (g ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, ih]

theorem sumMemRange_20 (hg : ∀ h ∈ H, g h ∈ H) {x c : W} (hx : g x - x - c ∈ H) (N : ℕ) :
    (g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c ∈ H := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (g ^ (N + 1)) x - x - ∑ i ∈ Finset.range (N + 1), (g ^ i) c =
        (g ^ N) (g x - x - c) + ((g ^ N) x - x - ∑ i ∈ Finset.range N, (g ^ i) c) := by
      rw [Finset.sum_range_succ, pow_succ, Module.End.mul_apply, map_sub, map_sub]
      abel
    rw [e]
    exact H.add_mem (powMemR_2 H hg N hx) ih

theorem powMemH_2 (hg : ∀ h ∈ H, g h ∈ H) {x x₀ c : W} (hx : g x - x - c ∈ H) (hx₀ : g x₀ - x₀ - c ∈ H)
    {N : ℕ} (hN : (g ^ N) x₀ = x₀) : (g ^ N) x - x ∈ H := by
  convert H.sub_mem (sumMemRange_20 H hg hx N) (sumMemRange_20 H hg hx₀ N) using 1
  rw [hN]
  abel

theorem powMemH (hg : ∀ h ∈ H, g h ∈ H) {x : W} {M : ℕ} (hx : (g ^ M) x - x ∈ H) (k : ℕ) :
    (g ^ (M * k)) x - x ∈ H := by
  have h := sumMemRange_20 H (fun h hh => powMemR_2 H hg M hh) (x := x) (c := 0) (by simpa using hx) k
  simpa [← pow_mul] using h

theorem hMembership_3 (hg : ∀ h ∈ H, g h ∈ H) {Φ a b : Polynomial ℤ} {M : ℕ} {R : ℤ}
    (hab : a * Φ + b * (Polynomial.X ^ M - 1) = Polynomial.C R) {u : W} (h₁ : Polynomial.aeval g Φ u ∈ H)
    (h₂ : (g ^ M) u - u ∈ H) : R • u ∈ H := by
  have e := congrArg (fun p => Polynomial.aeval g p u) hab
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    LinearMap.add_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply,
    Module.algebraMap_end_apply] at e
  rw [← e]
  exact H.add_mem (polynomialMemH H hg a h₁) (by rw [← map_sub]; exact polynomialMemH H hg b h₂)

end Endomorphism

variable (S : UltrafilterTendstoTendstoCharZero)

theorem notNonemptyIffEqEmptyPoint {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    {P : S.G.Point K} {A : Set (S.G.Point S.E)} (h : S.MvPolynomialEvalCondition_8 P A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  obtain ⟨o, -, ho⟩ := (LogForms.Point.repInProof P).interiorInProof
  apply ho
  have := h.2 (X o) 1 (isHomogeneous_X _ _) (by simp [hA])
  simpa using this

theorem arithmeticActionEqP (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.Point S.E) : S.arithmeticActionImpl τ⁻¹ (S.arithmeticActionImpl τ p) = p := by
  rw [← Module.End.mul_apply, ← S.arithmeticActionIdentity, inv_mul_cancel, S.arithmeticActionEqEval, Module.End.one_apply]

theorem integralIffEmpty (O : ValuationSubring S.E) (a : S.G.Point S.E) :
    S.Integral O a ↔ ∃ x, a.SrcCompatAevalIffTgtData x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, hxO, o, ho, hvImpl⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at hvImpl
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, hvImpl, div_one]
    exact (O.valuation_le_one_iff _).2 (hxO l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem arithmeticActionMembership_8 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.Point K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.supportMatrix P ↔ S.arithmeticActionImpl τ p ∈ S.supportMatrix P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.Point S.E} (hb : b ∈ S.addSubgroupPoint P) :
    S.arithmeticActionImpl τ b ∈ S.addSubgroupPoint P := by
  rw [S.supportMatrixIff] at hb ⊢
  intro p hp
  have h1 : S.arithmeticActionImpl τ (S.arithmeticActionImpl τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.arithmeticActionIdentity, mul_inv_cancel, S.arithmeticActionEqEval, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end CorollariesLogCotangentCondition_25

open CorollariesLogCotangentCondition_25 in
theorem hdenseHc : CorollariesLogCotangentCondition_25 := by
  intro hCE hSC hMem_2 hdenseHc_2 hGE isOfFinAddOrderInProof_5 subfieldInvFun hRMembership hValueNonneg_31 S K _ _ _ _ P logHeightInProof_20 hgen Γ₀ hoInProof hdenseImpl c hc c' hc'
  classical
  obtain ⟨hclosed, -⟩ := hSC S K P hgen
  obtain ⟨S₀, hCardIdentity_4⟩ := hCE S (S.addSubgroupPoint P) hclosed
  obtain ⟨n₀, hn₀, hFixingSubgroup_5⟩ := hCardIdentity_4.nNeAddSubgroup
  obtain ⟨hHclosed_2, -, hHclosed, -⟩ := hCardIdentity_4
  obtain ⟨F₁, hF₁, hFixingSubgroup_4, hFixingSubgroup_7⟩ := hMem_2 S K P
  obtain ⟨F₂, hF₂, hFixingSubgroup_10⟩ := hRMembership S K P hgen
  haveI := hF₁; haveI := hF₂
  obtain ⟨F, A, Φ, hMemUnionLeftIdentity_2, hF, hA, hAdiv, hΦ, σ, hσ, hτ⟩ :=
    subfieldInvFun S K P logHeightInProof_20 hgen Γ₀ hoInProof hdenseImpl (F₁ ⊔ F₂) inferInstance
  have hSpecMapEqCover_2 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_left.trans hMemUnionLeftIdentity_2)
  have hSpecMapEqCover : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans hMemUnionLeftIdentity_2)
  have hfSImpl : ∀ h ∈ S.addSubgroupPoint P, S.arithmeticActionImpl σ h ∈ S.addSubgroupPoint P := fun h hh =>
    arithmeticActionMembership_8 S P F₁.fixingSubgroup hFixingSubgroup_4 (hSpecMapEqCover_2 hσ) hh
  have mvPowerSeriesConstantCoeff_4 : Φ ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
    have h1 := congrArg (Polynomial.eval 1) h
    have h2 : (0 : ℤ) = R := by simpa using h1
    exact hR h2.symm
  have hper : ∀ B ⊆ A, S.MvPolynomialEvalCondition_8 P B → ∃ M : ℕ, M ≠ 0 ∧ ∃ B' ⊆ B, S.MvPolynomialEvalCondition_8 P B' ∧
      ∀ t ∈ B', (S.arithmeticActionImpl σ ^ M) t - t ∈ S.addSubgroupPoint P := by
    intro B hBA hB
    have hrel : ∀ t ∈ B, Polynomial.aeval (S.arithmeticActionImpl σ) (Φ * (Polynomial.X - Polynomial.C 1)) t ∈ S.addSubgroupPoint P := by
      intro t ht
      have e : Polynomial.aeval (S.arithmeticActionImpl σ) (Polynomial.X - Polynomial.C 1 : Polynomial ℤ) t = S.arithmeticActionImpl σ t - t := by simp
      rw [map_mul, Module.End.mul_apply, e]
      exact ((hτ σ hσ).2 t (hBA ht)).2
    obtain ⟨j, c₀, hj, hB'⟩ := hFixingSubgroup_10 σ (hSpecMapEqCover hσ) _ (mul_ne_zero mvPowerSeriesConstantCoeff_4 (Polynomial.X_sub_C_ne_zero 1)) B hB hrel
    obtain ⟨t₀, ht₀⟩ := notNonemptyIffEqEmptyPoint S hB'
    obtain ⟨N, hN, hFixingSubgroup_12⟩ := S.jNeArithmeticAction σ t₀
    refine ⟨j * N, mul_ne_zero hj hN, _, fun t ht => ht.1, hB', fun t ht => ?_⟩
    have hgjImpl : ∀ h ∈ S.addSubgroupPoint P, (S.arithmeticActionImpl σ ^ j) h ∈ S.addSubgroupPoint P := fun h hh => powMemR_2 _ hfSImpl j hh
    have hfix : ((S.arithmeticActionImpl σ ^ j) ^ N) t₀ = t₀ := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact powEqZ_3 hFixingSubgroup_12 j
    rw [pow_mul]
    exact powMemH_2 _ hgjImpl ht.2 ht₀.2 hfix
  have isOfFinAddOrderInProof_6 : ∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, n • (S.arithmeticActionImpl τ t - t) = 0 := by
    intro t ht
    obtain ⟨n, hn, hnt⟩ := hAdiv t ht
    refine ⟨n, hn, fun τ hτ' => ?_⟩
    rw [smul_sub, ← map_nsmul, (hτ τ hτ').1 _ hnt, sub_self]
  let ord : (S.E ≃ₐ[S.k] S.E) → S.G.Point S.E → ℕ := fun τ t =>
    addOrderOf (QuotientAddGroup.mk (s := S.addSubgroupPoint P) (S.arithmeticActionImpl τ t - t))
  have hFixingSubgroupEqBy : ∀ t ∈ A, ∃ n : ℕ, ∀ τ ∈ F.fixingSubgroup, 0 < ord τ t ∧ ord τ t ≤ n := by
    intro t ht
    obtain ⟨n, hn, h⟩ := isOfFinAddOrderInProof_6 t ht
    refine ⟨n, fun τ hτ' => ?_⟩
    have hz : n • (QuotientAddGroup.mk (s := S.addSubgroupPoint P) (S.arithmeticActionImpl τ t - t)) = 0 := by
      rw [← QuotientAddGroup.mk_nsmul, h τ hτ', QuotientAddGroup.mk_zero]
    exact ⟨IsOfFinAddOrder.addOrderOf_pos (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hz⟩),
      addOrderOf_le_of_nsmul_eq_zero (Nat.pos_of_ne_zero hn) hz⟩
  have hmax : ∀ t ∈ A, ∃ τ ∈ F.fixingSubgroup, ∀ τ' ∈ F.fixingSubgroup, ord τ' t ≤ ord τ t := by
    intro t ht
    obtain ⟨n, hn⟩ := hFixingSubgroupEqBy t ht
    let V : Set ℕ := {m | ∃ τ ∈ F.fixingSubgroup, ord τ t = m}
    have hNeInProof : V.Nonempty := ⟨_, 1, one_mem _, rfl⟩
    have hbdd : BddAbove V := ⟨n, by rintro _ ⟨τ, hτ', rfl⟩; exact (hn τ hτ').2⟩
    obtain ⟨τ, hτ', heq⟩ := Nat.sSup_mem hNeInProof hbdd
    exact ⟨τ, hτ', fun τ' isSymmInProof_33 => heq ▸ le_csSup hbdd ⟨τ', isSymmInProof_33, rfl⟩⟩
  choose! mvPowerSeriesFac fixingSubgroupInProof_3 fixingSubgroupInProof using hmax
  obtain ⟨M₁, hM₁, A₁, hAbsOfPos_2, hA₁, hSubsetRfl⟩ := hper A subset_rfl hA
  let A' : Set (S.G.Point S.E) := (fun t => S.arithmeticActionImpl (mvPowerSeriesFac t) t) '' A₁
  have hAdjoinIdentity_2 : A' ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact ((hτ _ (fixingSubgroupInProof_3 t (hAbsOfPos_2 ht))).2 t (hAbsOfPos_2 ht)).1
  have hA' : S.MvPolynomialEvalCondition_8 P A' :=
    ⟨hAdjoinIdentity_2.trans hA.1, hFixingSubgroup_7 A₁ A' hA₁.2 fun p hp => ⟨mvPowerSeriesFac p, hSpecMapEqCover_2 (fixingSubgroupInProof_3 p (hAbsOfPos_2 hp)), p, hp, rfl⟩⟩
  obtain ⟨M₂, hM₂, A₂, hHA_6, hA₂, hHA_7⟩ := hper A' hAdjoinIdentity_2 hA'
  let A₃ : Set (S.G.Point S.E) := {t ∈ A₁ | S.arithmeticActionImpl (mvPowerSeriesFac t) t ∈ A₂}
  have hSumIdentity_5 : S.MvPolynomialEvalCondition_8 P A₃ := by
    refine ⟨fun t ht => hA.1 (hAbsOfPos_2 ht.1), hFixingSubgroup_7 A₂ A₃ hA₂.2 fun p hp => ?_⟩
    obtain ⟨s, hs, rfl⟩ := hHA_6 hp
    refine ⟨(mvPowerSeriesFac s)⁻¹, hSpecMapEqCover_2 (inv_mem (fixingSubgroupInProof_3 s (hAbsOfPos_2 hs))), ?_⟩
    rw [arithmeticActionEqP]
    exact ⟨hs, hp⟩
  obtain ⟨a, b, R, hR, hab⟩ := hΦ (M₁ * M₂) (mul_ne_zero hM₁ hM₂)
  have aevalInProof_82 : ∀ t ∈ A₃, R • (S.arithmeticActionImpl (mvPowerSeriesFac t) t - t) ∈ S.addSubgroupPoint P := by
    intro t ht
    have htA := hAbsOfPos_2 ht.1
    refine hMembership_3 _ hfSImpl hab ((hτ _ (fixingSubgroupInProof_3 t htA)).2 t htA).2 ?_
    have h1 := powMemH _ hfSImpl (hSubsetRfl t ht.1) M₂
    have h2 := powMemH _ hfSImpl (hHA_7 _ ht.2) M₁
    rw [mul_comm M₂] at h2
    rw [map_sub]
    convert (S.addSubgroupPoint P).sub_mem h2 h1 using 1
    abel
  have hfactImpl : ∀ t ∈ A₃, ∀ τ ∈ F.fixingSubgroup, R.natAbs.factorial • (S.arithmeticActionImpl τ t - t) ∈ S.addSubgroupPoint P := by
    intro t ht τ hτ'
    have htA := hAbsOfPos_2 ht.1
    have hdvd : ord (mvPowerSeriesFac t) t ∣ R.natAbs := by
      refine Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 ?_)
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
      exact aevalInProof_82 t ht
    have hle := (fixingSubgroupInProof t htA τ hτ').trans (Nat.le_of_dvd (Int.natAbs_pos.2 hR) hdvd)
    obtain ⟨n, hn⟩ := hFixingSubgroupEqBy t htA
    have h := addOrderOf_dvd_iff_nsmul_eq_zero.1 (Nat.dvd_factorial (hn τ hτ').1 hle)
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨filterEmb, hsatImpl⟩ := logHeightInProof_20
  obtain ⟨g, hg⟩ := hoInProof
  choose rationalPointAlgebraicNumbersMem subringIdentity_58 using fun γ : S.G.Point S.E => (LogForms.Point.repInProof γ).interiorInProof
  let T : Finset S.E := T₃ ∪ filterEmb.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (rationalPointAlgebraicNumbersMem γ)
  have hint : ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → ∀ x : S.G.Point S.E,
      (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Γ₀) → ∀ m : ℕ, S.Integral O (m • x) := by
    intro O hTO x hx m
    have hMemUnionLeftIdentity_9 : ∀ t ∈ T₃, t ∈ O := fun t ht => hTO t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
    have hT₄ : ∀ t ∈ filterEmb, algebraMap S.k S.E t ∈ O := fun t ht =>
      hTO _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
    have hRepIdentity_3 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (rationalPointAlgebraicNumbersMem γ) ∈ O := fun γ hγ l =>
      hTO _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
    obtain ⟨H, -, hH, -, -⟩ := isOfFinAddOrderInProof_5 S O (hT₃ O hMemUnionLeftIdentity_9)
    have hIsIntegralIff : ∀ γ ∈ (g : Set (S.G.Point S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((integralIffEmpty S O γ).2 ⟨_, LogForms.Point.repInProof γ, rationalPointAlgebraicNumbersMem γ, (subringIdentity_58 γ).1, (subringIdentity_58 γ).2, hRepIdentity_3 γ hγ⟩)
    have hAddSubgroupIdentity_2 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 hIsIntegralIff
    obtain ⟨n, hn, hnx⟩ := hx
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (integralIffEmpty S O _).1 ((hH _).1 (hAddSubgroupIdentity_2 hnx))
    have isIntegralInProof_186 : S.Integral O x := (integralIffEmpty S O x).2 ⟨_, LogForms.Point.repInProof x,
      hsatImpl S.E O hT₄ n x _ y hn (LogForms.Point.repInProof x) hy ⟨o, ho, hyo, hyr⟩⟩
    exact (hH _).1 (H.nsmul_mem ((hH x).2 isIntegralInProof_186) m)
  have hR' : n₀ * R.natAbs.factorial ≠ 0 := mul_ne_zero hn₀ (Nat.factorial_ne_zero _)
  have hFilterIdentity_4 : S.StepSubmoduleSystemCondition P P := by
    refine hValueNonneg_31 _ hR' S K P hgen S₀ hHclosed_2 hHclosed F hF T A₃ hSumIdentity_5 fun x hx => ⟨fun τ hτ' => ?_, fun O hO =>
      hint O hO x (hAdiv x (hAbsOfPos_2 hx.1)) _⟩
    rw [map_nsmul, ← smul_sub, mul_smul]
    exact hFixingSubgroup_5 _ (hfactImpl x hx τ hτ')
  exact hdenseHc_2 S K K P P hgen hFilterIdentity_4 c hc c' hc'

end Corollaries.LogCotangent
