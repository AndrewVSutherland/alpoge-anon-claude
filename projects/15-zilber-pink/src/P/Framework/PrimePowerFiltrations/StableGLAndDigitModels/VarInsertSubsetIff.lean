module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.StableGL
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
open RadialMetricAction IsCompleteCAT0

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem dependsOnGt (f : Γ → Δ) (Z : MixedSampleSpace → Γ) : IsDeterminedBy (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem equivOfBijective {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) {f : Γ → Δ} (hf : Function.Bijective f) : IsUniformLocal (f ∘ E) :=
  h.comp (uniqueApplySymmApply (Equiv.ofBijective f hf))
theorem indHf {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : SubmoduleCondition_3 f) (hf' : SubmoduleCondition_3 f') : IsUniformLocal (pairVariables (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := indepIff.1 h
  exact indepIff.2 ⟨u.comp hf, u'.comp hf', i.mono (dependsOnGt f E) (dependsOnGt f' E')⟩
theorem addGt_2 [AddCommGroup Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E')) :
    IsUniformLocal (pairVariables (fun ω => E ω + E' ω) E') := equivOfBijective h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem existsIndRangeIdentity {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) : ∃ B : FamElimInrDepNilData, B.Is E :=
  (IsUniformLocal.rangeIdentity h (isRatLeSqrt Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def zMod_30 (s : Finset ℕ) {q : ℕ} (E : MixedSampleSpace → ZMod q) : MixedSampleSpace → s → ZMod p := fun ω i => digitAt p i (E ω)
theorem xEqY_10 {x y : ZMod (p ^ j)} (h : ∀ i < j, digitAt p i x = digitAt p i y) : x = y :=
  (bijectiveGtZMod _).1 (funext fun i => h i i.2)
theorem polynomialIdentityIffZMod {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    lowDigits p i x = lowDigits p i y ↔ ∀ l < i, digitAt p l x = digitAt p l y := by
  refine ⟨fun e l hl => ?_, fun h => xEqY_10 fun l hl => ?_⟩
  · rw [← zModIdentity_7 hl hi x, e, zModIdentity_7 hl hi y]
  · rw [zModIdentity_7 hl hi, zModIdentity_7 hl hi]; exact h l hl
theorem zModIdentity_163 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → digitAt p l x = digitAt p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [digitAt, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (xEqY_10 fun m hm => ?_)
  simpa only [digitAt, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem polynomialIdentityIdentity_8 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    lowDigits p j (down p n x) = down p j (lowDigits p (j + 1) x) := xEqY_10 fun l hl => by
  rw [zModIdentity_7 hl h, zModIdentity_27, zModIdentity_27, zModIdentity_7 (by omega : l + 1 < j + 1) (by omega)]
variable {E : MixedSampleSpace → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem zModIdentity_40 {Γ : Type} {Z : MixedSampleSpace → Γ} : IsDeterminedBy (zMod_30 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, digitAt p i (E ω) = digitAt p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem zMod_46 {Γ : Type} {Z : MixedSampleSpace → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, digitAt p i (E ω) = digitAt p i (E ω')) → Z ω = Z ω') : IsDeterminedBy Z (zMod_30 p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem zMod_189 (h : s ⊆ t) : IsDeterminedBy (zMod_30 p s E) (zMod_30 p t E) :=
  zModIdentity_40.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem zMod_134 {i : ℕ} (h : i ∈ s) : IsDeterminedBy (digitAt p i ∘ E) (zMod_30 p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem xEqY_92 {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, digitAt p i x = digitAt p i y)
    (h' : ∀ i ∈ Finset.range j \ s, digitAt p i x = digitAt p i y) : x = y :=
  xEqY_10 fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem zModGt (hE : IsUniformLocal E) : IsUniformLocal fun ω (i : Fin j) => (digitAt p i ∘ E) ω :=
  equivOfBijective hE (bijectiveGtZMod _)
theorem zMod_17 (hE : IsUniformLocal E) {i : ℕ} (hi : i < j) : IsUniformLocal (digitAt p i ∘ E) :=
  hE.comp (zModZMod hi)
theorem zModRange (hE : IsUniformLocal E) (hs : s ⊆ Finset.range j) :
    IsUniformLocal (pairVariables (zMod_30 p s E) (zMod_30 p (Finset.range j \ s) E)) := by
  refine equivOfBijective hE (f :=
    fun x => (fun i : s => digitAt p i x, fun i : ↥(Finset.range j \ s) => digitAt p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => xEqY_92 (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    Finset.card_sdiff_of_subset hs, Finset.card_range, ← pow_add] at this ⊢
  rw [Nat.add_sub_cancel' this]
theorem indepZMod (hE : IsUniformLocal E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (zMod_30 p s E) (zMod_30 p t E) :=
      ((indepIff.1 (zModRange hE hs)).2.2).mono (fun _ _ e => e)
    (zMod_189 fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem indepZMod_2 (hE : IsUniformLocal E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (digitAt p i ∘ E) (digitAt p l ∘ E) :=
  (indepZMod hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (zMod_134 (Finset.mem_singleton_self i))
    (zMod_134 (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : GaussianGeometry K}
theorem polynomialIdentityEqZMod_2 {i : ℕ} (hi : i ≤ j) : entropyFiltration W (lowDigits p i ∘ E) = entropyFiltration W (zMod_30 p (Finset.range i) E) :=
  leAntisymmSetoidBoundEq (zMod_46 fun _ _ e => (polynomialIdentityIffZMod hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (zModIdentity_40.2 fun _ _ e l hl => (polynomialIdentityIffZMod hi).1 e l (Finset.mem_range.1 hl))
theorem powEqZMod {i : ℕ} (hi : i ≤ j) :
    entropyFiltration W (fun ω => (E ω).val / p ^ i) = entropyFiltration W (zMod_30 p (Finset.range j \ Finset.range i) E) :=
      leAntisymmSetoidBoundEq (zMod_46 fun _ _ e => (zModIdentity_163 hi).2 fun l h h' => e l (by simp; omega))
    (zModIdentity_40.2 fun _ _ e l hl => by
      simp at hl; exact (zModIdentity_163 hi).1 e l (by omega) (by omega))
theorem zModIdentity_75 (hE : IsUniformLocal E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    entropyFiltration W (zMod_30 p (insert a s) E) = entropyFiltration W (digitAt p a ∘ E) ⊞₂ entropyFiltration W (zMod_30 p s E) := by
  have ind : Indep (digitAt p a ∘ E) (zMod_30 p s E) :=
    (indepZMod hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (zMod_134 (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (entropyFiltration_pair_and_orthogonal_of_indep ind).1]
  exact leAntisymmSetoidBoundEq (zModIdentity_40.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (zMod_134 (Finset.mem_insert_self a s) _ _ e)
      (zMod_189 (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem zModEqZero_4 : entropyFiltration W (zMod_30 p ∅ E) = 0 := by
  rw [show zMod_30 p ∅ E = fun _ => zMod_30 p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, valueEqZero_20]
theorem zModMembership_3 (hE : IsUniformLocal E) {𝒦 : Set W.M.F} (h : SmulBoxSpanDisjointUnionRightData 𝒦)
    (hd : ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : entropyFiltration W (zMod_30 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact zModEqZero_4 (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [zModIdentity_75 hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
theorem zModEqSpan_2 (hE : IsUniformLocal E) {𝒦 : Set W.M.F} (h : SmulBoxMatrixInfixlData 𝒦)
    (hd : ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : entropyFiltration W (zMod_30 p s E) = boxSum s fun i => entropyFiltration W (digitAt p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => rw [zModEqZero_4]; simp [boxSum]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, entropyFiltration W (digitAt p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [zModIdentity_75 hE ha hs, spanIdentity_4 h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem zModIdentity_38 : entropyFiltration W E = entropyFiltration W (zMod_30 p (Finset.range j) E) :=
  leAntisymmSetoidBoundEq (zMod_46 fun _ _ e => xEqY_10 fun l hl => e l (Finset.mem_range.2 hl))
    (zModIdentity_40.2 fun _ _ e _ _ => congrArg _ e)
theorem existsZModRange (hE : IsUniformLocal E) {B : FamElimInrDepNilData} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.ArithmeticCondition B₁ B₂ ∧ B₁.Is (zMod_30 p s E) ∧ B₂.Is (zMod_30 p (Finset.range j \ s) E) := by
  refine FamElimInrDepNilData.fEqCoeff ((Setoid.ext fun ω ω' => ?_).trans hB) (zModRange hE hs)
  exact ⟨fun e => xEqY_92 (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (digitAt p (i : ℕ)) e)
    (funext fun i => congrArg (digitAt p (i : ℕ)) e)⟩
variable [W.IsDense]
theorem zModStrictBound (hE : IsUniformLocal E) :
    ∃ 𝒦 : Set W.M.F, SmulBoxMatrixInfixlData 𝒦 ∧ ∀ i < j, entropyFiltration W (digitAt p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, spanInProof_19, hx, -⟩ := matrixConditionMembership (W := W) (iffCardSubmoduleIndep.1 (zModGt hE)).2
    fun _ => ⟨matrixCondition (hE.1.comp _), submoduleMatrix_3 (hE.1.comp _)⟩
  exact ⟨𝒦, spanInProof_19, fun i hi => hx ⟨i, hi⟩⟩
theorem matrixConditionSubmoduleMatrix_4 (hE : IsUniformLocal E) {B : FamElimInrDepNilData} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = entropyFiltration W (zMod_30 p s E)) (hn' : n' = entropyFiltration W (zMod_30 p (Finset.range j \ s) E) ⊞₂ B.existsCharZeroIsAlgClosed W) :
    n ⊞₂ n' = 0 ∧ (IsPolarToInvariants n ∧ SubmoduleMatrixSubmoduleSize_2 n) ∧ (IsPolarToInvariants n' ∧ SubmoduleMatrixSubmoduleSize_2 n') ∧
      (∀ i < j, ∀ y, IsFixedByStabilizer (digitAt p i ∘ E) y → IdealIndRenameBindData n n' y) ∧
      IdealIndRenameBindData n n' (B.existsCharZeroIsAlgClosed W) ∧ ∀ y, B.subalgebraMvPolynomial W y → IdealIndRenameBindData n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := existsZModRange hE hB hs
  obtain ⟨-, hTopIdentity_60, hNegTopIdentity⟩ := sp.topIdentity (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← hNegTopIdentity]
  have par : ∀ y, B₁.subringInProof_3 y ∨ B₁.subalgebraMvPolynomial W y → IdealIndRenameBindData (B₁.top W) (B₁.existsCharZeroIsAlgClosed W) y := fun y hy =>
    (B₁.topInProof.sEqStep y).1 (hy.elim FamElimInrDepNilData.topInProof_3 FamElimInrDepNilData.lamInProof_4)
  refine ⟨B₁.topInProof, ⟨B₁.topInProof_2.1, B₁.subringTop.1.monoSubsetUnionLeft⟩, ⟨B₁.topInProof_2.2, B₁.subringTop.2.monoSubsetUnionLeft⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.existsMvPolynomialAeval hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (zMod_134 h)).on h₁.ge)
    · exact .inr (sp.subringIffSubmoduleMatrix ((hy.mono (zMod_134 (by simp [h, hi]))).on h₂.ge))
  · rw [hTopIdentity_60]
    exact IdealIndRenameBindData.box B₁.topInProof (par _ (.inl B₁.subringTop.2)) (par _ (.inr (sp.subringIffSubmoduleMatrix B₂.subringTop.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (MixedSampleSpace → Γ) → W.M.F}
omit [W.IsDense] in
theorem actInProof_8 (h : Le x y) (hx : ∀ E, IsUniformLocal E → x E = x' E) (hy : ∀ E, IsUniformLocal E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (ExportDependsOnTheory.submoduleSubmoduleHA (addGt_2 hu)), ← hy _ (ExportDependsOnTheory.submoduleHASubmodule hu),
    ← hx _ (ExportDependsOnTheory.submoduleSubmoduleHA hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem actGt_4 (h : Le x y) {f : Δ → Γ} (hf : SubmoduleCondition_3 f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (indHf hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem eqvTopGt (h : IsCenteredEquivariant x) {f : Δ → Γ} (hf : SubmoduleCondition_3 f) : IsCenteredEquivariant fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.isCentered _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem eqvHy (h : Le x y) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) : IndepDistCondition 0 x E id (y E) :=
  fun E' hEImpl hi => (dist_eq_zero.2 (h E' E (indepIff.2 ⟨hEImpl, hE, hi⟩))).le
theorem aLeExp (hx : IsCenteredEquivariant x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  valuationIffComap.2 (iffHEIndepIff.2 fun E' hEImpl =>
    (iffHEIndepIff.1 (valuationIffComap.1 h) E' hEImpl).box hx (hy.aevalEqU hEImpl) (hy'.aevalEqU hEImpl))
theorem addIdentity_163 (hx : Eqv x) (h : Le x (entropyFiltration W)) {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Θ} (hE : IsUniformLocal E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    entropyFiltration W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = entropyFiltration W Z ⊞₂ x E := by
  have loc := hi.2.1
  have hHEIdentity_4 : IndepDistCondition 0 (entropyFiltration W) Z κ (entropyFiltration W Z) := fun E' hEImpl hi' => by
    have ind : Indep (fun ω => E' ω + κ (Z ω)) Z :=
      (Indep.mvPolynomialDvdAeval hEImpl hi' fun z => Equiv.addRight (κ z)).2
    refine (dist_eq_zero.2 ?_).le
    rw [← (entropyFiltration_pair_and_orthogonal_of_indep ind).1, ← (entropyFiltration_pair_and_orthogonal_of_indep hi').1]
    refine leAntisymmSetoidBoundEq (dependsOnGt (fun v => (v.1 + κ v.2, v.2)) (pairVariables E' Z)) fun _ _ e => ?_
    simp only [Prod.mk.injEq] at e ⊢
    simpa [e.2] using e
  have := dist_le_zero.1 (subringInProof_7 hx submoduleInProof_64 h loc (submoduleMatrix_3 loc) hHEIdentity_4 E hE hi)
  rw [boxMidIdentityEq, this, boxMidIdentityEq]
end Order

end ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
