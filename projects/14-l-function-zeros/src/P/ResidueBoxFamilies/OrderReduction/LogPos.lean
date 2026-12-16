module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.FamilyOperations.FamZMod
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

section Flat

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {K : Set X}

theorem foldrMemK_3 (hK : SmulBoxMatrixInfixlData K) {l : List X} (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons a l ih =>
    exact hK.box _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem foldrIdentity_17 (hK : SmulBoxMatrixInfixlData K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    simp only [List.foldr_cons]
    have hf : l.foldr (· ⊞₂ ·) 0 ∈ K := foldrMemK_3 hK fun x hx => hl x (by simp [hx])
    rw [← hK.elimInProof (hl b (by simp)) (hl a (by simp)) hf, ← hK.elimInProof (hl a (by simp)) (hl b (by simp)) hf,
      boxMidIdentityEq a b]
  | trans e₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

theorem foldrIdentity_16 (hK : SmulBoxMatrixInfixlData K) {l l' : List X} (hl : ∀ x ∈ l, x ∈ K)
    (hl' : ∀ x ∈ l', x ∈ K) :
    (l ++ l').foldr (· ⊞₂ ·) 0 = l.foldr (· ⊞₂ ·) 0 ⊞₂ l'.foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx]), hK.elimInProof (hl a (by simp))
      (foldrMemK_3 hK fun x hx => hl x (by simp [hx])) (foldrMemK_3 hK hl')]

theorem spanIdentity_145 {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] (hK : SmulBoxMatrixInfixlData K)
    (d : σ' ⊕ σ'' ≃ σ) {u : σ → X} (hu : ∀ α, u α ∈ K) :
    boxSum Finset.univ u =
      boxSum Finset.univ (fun a => u (d (Sum.inl a))) ⊞₂ boxSum Finset.univ (fun b => u (d (Sum.inr b))) := by
  unfold boxSum
  have e₁ : (Finset.univ : Finset σ').toList.map (fun a => u (d (Sum.inl a))) =
      ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).map u := by
    simp [List.map_map, Function.comp_def]
  have e₂ : (Finset.univ : Finset σ'').toList.map (fun b => u (d (Sum.inr b))) =
      ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).map u := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e₂, ← foldrIdentity_16 hK (by simp [hu]) (by simp [hu]), ← List.map_append]
  refine foldrIdentity_17 hK (List.Perm.map u ?_) (by simp [hu])
  have hn₁ : ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inl_injective)
  have hn₂ : ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inr_injective)
  have hn : (((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))) ++
      (Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup := by
    refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    simp
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn]
  intro α
  simp only [Finset.mem_toList, Finset.mem_univ, true_iff, List.mem_append, List.mem_map]
  rcases hα : d.symm α with a | b
  · exact Or.inl ⟨a, by simp, by rw [← hα]; simp⟩
  · exact Or.inr ⟨b, by simp, by rw [← hα]; simp⟩

end Flat

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem uIdentity_26 {Γ : Type} {Z : MixedSampleSpace → Γ} {u : w.A.M.F} (hu : ResidueGeometry.IsFixedByStabilizer Z u) : projFixedByStabilizer Z u = u := by
  unfold projFixedByStabilizer
  exact IsCompleteCAT0.projEqX (SmulBoxSpanDisjointUnionRightData.projIdentitySmul (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2) hu

section Drop

variable {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ'']
  [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem inlIdentity_105 (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (a : σ') : boxInProof_19 d V (d (Sum.inl a)) = V.1 a := by
  simp [boxInProof_19]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem inrIdentity_44 (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (b : σ'') : boxInProof_19 d V (d (Sum.inr b)) = V.2 b := by
  simp [boxInProof_19]

theorem famIdentity_2 (F : ∀ α, FamImpl w (ZMod (q α))) (X : MixedSampleSpace → Box fun a : σ' => q (d (Sum.inl a)))
    (hX : IsUniformLocal X) : (famZMod_12 d (FamImpl.productSubmodules F)).Y X = (FamImpl.productSubmodules fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU, hUX⟩ := isRatLeSqrt (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.2 ⟨hX, hU, hUX.symm⟩
  have hV : IsUniformLocal fun o => boxInProof_19 d (pairVariables X U o) := comapGt (boxInProof_15 d) _ evalInProof_31
  have hZImpl := iffCardSubmoduleIndep (E := fun α o => boxInProof_19 d (pairVariables X U o) α) |>.1 hV
  have hxNImpl : ∀ α, IsPolarToInvariants ((F α).Y fun o => boxInProof_19 d (pairVariables X U o) α) ∧
      ResidueGeometry.IsFixedByStabilizer (fun o => boxInProof_19 d (pairVariables X U o) α) ((F α).Y fun o => boxInProof_19 d (pairVariables X U o) α) :=
    fun α => ⟨matrixCondition_2 ((F α).mean _ (hZImpl.1 α)), (F α).fix _ (hZImpl.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := matrixConditionMembership hZImpl.2 hxNImpl
  have edgeInProof_6 : (fun a => (F (d (Sum.inl a))).Y fun o => boxInProof_19 d (pairVariables X U o) (d (Sum.inl a))) =
      fun a => (F (d (Sum.inl a))).Y fun o => X o a := by
    funext a
    congr 1
    funext o
    exact inlIdentity_105 d _ a
  have hdrop : (fun b => (F (d (Sum.inr b))).Y fun o => boxInProof_19 d (pairVariables X U o) (d (Sum.inr b))) =
      fun b => (F (d (Sum.inr b))).Y fun o => U o b := by
    funext b
    congr 1
    funext o
    exact inrIdentity_44 d _ b
  have hfix : ResidueGeometry.IsFixedByStabilizer X ((FamImpl.productSubmodules fun a => F (d (Sum.inl a))).Y X) :=
    (FamImpl.productSubmodules fun a => F (d (Sum.inl a))).fix X hX
  have hFamIdentity_6 : ResidueGeometry.IsFixedByStabilizer U ((FamImpl.productSubmodules fun b => F (d (Sum.inr b))).Y U) :=
    (FamImpl.productSubmodules fun b => F (d (Sum.inr b))).fix U hU
  have hNUImpl : IsPolarToInvariants ((FamImpl.productSubmodules fun b => F (d (Sum.inr b))).Y U) :=
    matrixCondition_2 ((FamImpl.productSubmodules fun b => F (d (Sum.inr b))).mean U hU)
  rw [famZMod_12, pushIdentity _ X U evalInProof_31]
  change projFixedByStabilizer X (boxSum Finset.univ fun α => (F α).Y fun o => boxInProof_19 d (pairVariables X U o) α) = _
  rw [spanIdentity_145 hK d hxK, edgeInProof_6, hdrop, boxMidIdentityEq]
  change projFixedByStabilizer X ((FamImpl.productSubmodules fun b => F (d (Sum.inr b))).Y U ⊞₂ (FamImpl.productSubmodules fun a => F (d (Sum.inl a))).Y X) = _
  rw [projectionToBaseCongrMatrixEq hUX (fun _ _ e => e) hNUImpl hFamIdentity_6 hfix, uIdentity_26 hfix]

theorem comapSubmoduleIdentity_79 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f g : Γ' → Γ} (hfg : f = g)
    (hf : ResidueGeometry.SubmoduleCondition_3 f) (hg : ResidueGeometry.SubmoduleCondition_3 g) (y : FamImpl w Γ) : comapSubmodule f hf y = comapSubmodule g hg y := by
  subst hfg
  rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem surjectiveInlIdentity : (boxInProof_19 d (q := q)) = fun V => (ResidueFamilyEstimates.zModInl d.symm q).symm V := by
  funext V α
  obtain ⟨s, rfl⟩ := d.surjective α
  rcases s with a | b
  · rw [inlIdentity_105]
    show V.1 a = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inl a))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  · rw [inrIdentity_44]
    show V.2 b = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inr b))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

theorem unfoldEqInProof_21 (y : FamImpl w (Box q)) : famZMod_12 d y = ResidueFamilyEstimates.famZMod_25 d.symm y := by
  unfold famZMod_12 ResidueFamilyEstimates.famZMod_25
  congr 1
  exact comapSubmoduleIdentity_79 (surjectiveInlIdentity d) _ _ _

end Drop

theorem mulLeMulOfNonnegRightSqrtNonneg {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {y : FamImpl w (∀ α, ZMod (q α))} {lo U U' δ δ' : ℝ} (hy : ResidueFamilyEstimates.AlgebraMapCondition_2 sc p y lo U δ)
    (hU : U' ≤ U) (hδ : δ ≤ δ') : ResidueFamilyEstimates.AlgebraMapCondition_2 sc p y lo U' δ' := by
  intro Q _ hQ hQl J
  obtain ⟨hb, hd⟩ := hy Q hQ (fun α => ⟨(hQl α).1, (hQl α).2.trans hU⟩) J
  exact ⟨hb, fun A X modInProof => (hd A X modInProof).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))⟩

theorem logPos_26 {q : ℕ} (hq : 1 ≤ q) {T lo U : ℝ} (hT : 100 ≤ T)
    (hLogLeU : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hMaxIdentity : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ coefficientNormInProof
  have ha : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set M := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hM1 : 1 ≤ M := ha.trans (le_max_left _ _)
  have logInProof_165 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have hQdisj : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    linarith
  have hQPos : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast hQPos, (le_max_left _ _).trans logInProof_165, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos lo) ((le_max_right _ _).trans logInProof_165)
  · have hLogBound_37 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have hLogEqLogNonneg_5 : 0 ≤ Real.log T := Real.log_nonneg coefficientNormInProof
    have hMeasureLeAdd : Real.log M ≤ max (Real.log q + 10 * Real.log T) lo := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp lo) with hle | hle
      · rw [hM, max_eq_right hle, Real.log_exp]
        exact le_max_right _ _
      · rw [hM, max_eq_left hle, Real.log_mul (by linarith : (0 : ℝ) < q).ne'
          (pow_pos (by linarith : (0 : ℝ) < T) 10).ne', Real.log_pow]
        push_cast
        exact le_max_left _ _
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log hQPos hQdisj
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ U := by
        rcases le_total (Real.log q + 10 * Real.log T) lo with hle | hle
        · rw [max_eq_right hle] at hMeasureLeAdd
          linarith
        · rw [max_eq_left hle] at hMeasureLeAdd
          linarith

end ArtinLSeries.BoxShearEstimates
