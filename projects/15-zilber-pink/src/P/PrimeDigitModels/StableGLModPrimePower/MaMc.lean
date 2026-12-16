module
public import P.PrimeDigitModels.StableGLModPrimePower.UXYOnGoal
public import P.PrimeDigitModels.StableGLModPrimePower.PolynomialIdentityIdentity
public import P.PrimeDigitModels.StableGLModPrimePower.SubmoduleMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
open _root_.ArithmeticProofFramework
open RadialMetricAction ResidueGeometry
variable {p : ℕ} [Fact p.Prime]

section flatInProof_16
variable {γ γ' : ℝ → ℝ≥0} {η l : ℝ}

theorem mulCommFilterEq (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by
  simp only [weightInner, mul_comm]

theorem valueEqZero_149 (γ : ℝ → ℝ≥0) : weightInner p γ 0 = 0 := by
  simp [weightInner]

theorem sumIdentity_61 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hγ : IsWindowRangeWeight p γ)
    (hf : ∀ i ∈ s, IsWindowRangeWeight p (f i)) : weightInner p γ (∑ i ∈ s, f i) = ∑ i ∈ s, weightInner p γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_149]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, measurePrimeIdentity hf.1.1 (IsWindowRangeWeight.mprInProof hf.2).1 hγ.1, ih hf.2]

abbrev tendstoGtElimDistinct (η l : ℝ) : ℝ → ℝ≥0 := (lo η l).toNNReal • windowIndicator η l

omit [Fact p.Prime] in
theorem integralConstMulLe (h : ResidueGeometry.IsAdmissibleWindow p η l) : l / 2 ≤ lo η l := by
  unfold lo
  nlinarith [h.expLeY, h.eta_lt]

theorem powIdentity_129 (h : ResidueGeometry.IsAdmissibleWindow p η l) :
    weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) = lo η l ^ 2 * windowMass η := by
  have existsToAlgebraIsIntegral : 0 ≤ lo η l := le_trans (by linarith [h.expLeY]) (integralConstMulLe h)
  have e : ∀ μ, (tendstoGtElimDistinct η l μ : ℝ) * tendstoGtElimDistinct η l μ = lo η l ^ 2 * (windowIndicator η l μ : ℝ) := fun μ => by
    by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ, Real.coe_toNNReal _ existsToAlgebraIsIntegral, sq]
  simp only [weightInner, e, MeasureTheory.integral_const_mul, h.indicatorBaseIdentity.1]

theorem valueEqZero_309 {l' : ℝ} (h : hiEnd η l ≤ lo η l') : weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l') = 0 := by
  have e : ∀ μ, (tendstoGtElimDistinct η l μ : ℝ) * tendstoGtElimDistinct η l' μ = 0 := fun μ => by
    by_cases hμ : μ ∈ window η l
    · have : μ ∉ window η l' := fun h' => lt_irrefl μ ((hμ.2.trans_le h).trans h'.1)
      simp [windowIndicator, this]
    · simp [windowIndicator, hμ]
  unfold weightInner
  rw [MeasureTheory.integral_congr_ae (.of_forall e), MeasureTheory.integral_zero]

theorem sumIdentity_51 {Λ : Finset ℝ} (h : IsDenseHjTheory.ParDisjointSpanSpanData p η Λ) (hI : ∀ l ∈ Λ, window η l ⊆ windowRange p) :
    weightInner p (∑ l ∈ Λ, tendstoGtElimDistinct η l) (∑ l ∈ Λ, tendstoGtElimDistinct η l) =
      ∑ l ∈ Λ, weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) := by
  have pf : ∀ l ∈ Λ, IsWindowRangeWeight p (tendstoGtElimDistinct η l) := fun l hl => (filterIndicatorBase (hI l hl)).smul _
  rw [sumIdentity_61 (IsWindowRangeWeight.mprInProof pf) pf]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [mulCommFilterEq, sumIdentity_61 (pf l hl) pf]
  refine Finset.sum_eq_single l (fun l' hl' ne => ?_) (absurd hl)
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [mulCommFilterEq]
    exact valueEqZero_309 (h.disjointSpan l' hl' l hl lt)
  · exact valueEqZero_309 (h.disjointSpan l hl l' hl' lt)

theorem gamBound {U : Set ℝ} (h : window η l ⊆ U) : tendstoGtElimDistinct η l ≤ gam U := by
  intro μ
  by_cases hμ : μ ∈ window η l
  · simp [windowIndicator, gam, hμ, h hμ]
    exact Real.toNNReal_le_toNNReal hμ.1.le
  · simp [windowIndicator, hμ]

theorem powBoundInProof_115 (h : ResidueGeometry.IsAdmissibleWindow p η l) {t : ℝ} (ht : 0 < t) (ht1Impl : t ≤ 1) (hη : η ≤ t ^ 2) :
    √(2 * (η * l) ^ 2 * windowMass η) ≤ 4 * t * weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) ∧
      2 * (η * l) ^ 2 * windowMass η ≤ 8 * t * weightInner p (tendstoGtElimDistinct η l) (tendstoGtElimDistinct η l) := by
  rw [powIdentity_129 h]
  have hValuePos_3 := h.eta_pos
  have hLtInProof := h.eta_lt
  have l2Impl := h.expLeY
  have hw : 2 * η / 3 ≤ windowMass η := by
    have := Real.one_sub_inv_le_log_of_pos
      (div_pos (by linarith) (by linarith) : 0 < (1 + η / 2) / (1 - η / 4))
    have key : (1 - η / 4) / (1 + η / 2) ≤ 1 - 2 * η / 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [inv_div] at this
    unfold windowMass
    linarith
  have hL : 15 / 16 * l ≤ lo η l := by unfold lo; nlinarith
  set L := lo η l
  have hl : l ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have hPowEqMulLeMulOfNonnegRight_3 : η * η ≤ t ^ 2 * η := mul_le_mul_of_nonneg_right hη hValuePos_3.le
  have finsuppStrictBound : 0 ≤ windowMass η := by linarith
  refine ⟨Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩, ?_⟩
  · calc _ = η * η * l ^ 2 * (2 * windowMass η) := by ring
      _ ≤ t ^ 2 * (3 / 2 * windowMass η) * (2 * L ^ 2) * (2 * windowMass η) := by gcongr; nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg (by positivity :      0 ≤ t ^ 2 * L ^ 2 * windowMass η ^ 2)
          (by nlinarith : 0 ≤ 16 * L ^ 2 - 6)]
  · have := mul_le_mul hl (by nlinarith : η * η ≤ t / 4) (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this finsuppStrictBound]
end flatInProof_16

variable {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} [W.IsDense] (S : PrimePowerFiltrationSystem D) {γ γ' : ℝ → ℝ≥0} {n : ℕ}

omit [W.IsDense] in
private theorem elimBoxEq {ℒ : Set W.M.F} (h : SmulBoxMatrixInfixlData ℒ) {a b c d : W.M.F} (ha : a ∈ ℒ) (hb : b ∈ ℒ)
    (hc : c ∈ ℒ) (hd : d ∈ ℒ) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.elimInProof ha hb (h.box _ hc _ hd), ← h.elimInProof hb hc hd, boxMidIdentityEq b c, h.elimInProof hc hb hd,
    ← h.elimInProof ha hc (h.box _ hb _ hd)]

theorem iciBound {A B : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables A B)) :
    ∃ ℒ : Set W.M.F, SmulBoxMatrixInfixlData ℒ ∧
    (∀ {γ j}, IsWindowRangeWeight p γ → j ≤ n → S.G γ n j A ∈ ℒ ∧ S.G γ n j B ∈ ℒ) ∧
    ∀ {γ γ' j j'}, IsWindowRangeWeight p γ → IsWindowRangeWeight p γ' → j ≤ n → j' ≤ n →
      conePairing (S.G γ n j A) (S.G γ' n j' B) = 0 := by
  have two : IsUniformLocal fun ω α => ![A, B] α ω := by
    convert hE.comp (uniqueApplySymmApply (finTwoArrowEquiv _).symm) using 1
    funext ω α
    fin_cases α <;> rfl
  obtain ⟨ℒ, flat, mem, -, supportIdentity⟩ := S.matrixEqZero_5 two
  exact ⟨ℒ, flat, fun hγ hj => ⟨mem 0 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)),
    mem 1 _ (.gen (.inl ⟨_, _, hγ, hj, rfl⟩))⟩, fun hγ hγ' hj hj' =>
    supportIdentity 0 1 _ _ (by decide) (.gen (.inl ⟨_, _, hγ, hj, rfl⟩)) (.gen (.inl ⟨_, _, hγ', hj', rfl⟩))⟩

theorem addIdentity_255 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    {A B : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables A B)) :
    S.G (γ + γ') n j A ⊞₂ S.G (γ + γ') n j' B =
      (S.G γ n j A ⊞₂ S.G γ n j' B) ⊞₂ (S.G γ' n j A ⊞₂ S.G γ' n j' B) := by
  obtain ⟨powMemMem, hComapEqHB, -⟩ := indepIff.1 hE
  obtain ⟨ℒ, flat, mem, -⟩ := iciBound S hE
  rw [S.addIdentity_39 hγ hγ' hj powMemMem, S.addIdentity_39 hγ hγ' hj' hComapEqHB]
  exact elimBoxEq flat (mem hγ hj).1 (mem hγ' hj).1 (mem hγ hj').2 (mem hγ' hj').2

theorem matrixNonneg_12 (hγ : IsWindowRangeWeight p γ) {j : ℕ} (hj : j ≤ n) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E)
    {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) : 0 ≤ conePairing u (S.G γ n j E) := by
  rw [matrixIdentity]
  exact matrixNonneg (S.eqvReflSubmoduleMatrix hγ hj) (S.diffHj hγ hγ le_rfl le_rfl hj) hE hu

variable {m : ℕ} {X Y : MixedSampleSpace → ZMod (p ^ (m + 1))}

abbrev onePointSubfield (γ : ℝ → ℝ≥0) (X Y : MixedSampleSpace → ZMod (p ^ (m + 1))) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  onePointSubfield_7 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev onePoint_3 (γ : ℝ → ℝ≥0) (X Y : MixedSampleSpace → ZMod (p ^ (m + 1))) : OnePoint (PrimeFieldClosure p) → W.M.F :=
  onePointSubfield_6 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y
abbrev zMod_25 (γ : ℝ → ℝ≥0) (X Y : MixedSampleSpace → ZMod (p ^ (m + 1))) (s : ZMod p) : W.M.F :=
  zMod_38 (S.G γ (m + 1) (m + 1)) (S.G γ (m + 1) m) X Y s

variable (hE : IsUniformLocal (pairVariables X Y))
include hE

omit [W.IsDense] in
private theorem zModGt_39 (c : ℕ) :
    IsUniformLocal (pairVariables (fun ω => X ω + (c : ZMod (p ^ (m + 1))) * Y ω) Y) := by
  simpa using IsDenseHjTheory.updateGt hE 1 c

omit [W.IsDense] in
theorem addGt_2 : IsUniformLocal (pairVariables (fun ω => X ω + Y ω) Y) := by
  simpa using zModGt_39 hE 1

theorem addIdentity_193 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (v) :
    onePointSubfield S (γ + γ') X Y v = onePointSubfield S γ X Y v ⊞₂ onePointSubfield S γ' X Y v := by
  obtain ⟨eqvInProof_51, setoidInProof_20, -⟩ := indepIff.1 hE
  simp only [onePointSubfield, onePointSubfield_7]
  rw [addIdentity_255 S hγ hγ' le_rfl m.le_succ (addGt_2 hE), S.addIdentity_39 hγ hγ' le_rfl eqvInProof_51,
    S.addIdentity_39 hγ hγ' le_rfl setoidInProof_20, unfoldEqInProof_2]

theorem onePointIdentity_25 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (v) :
    onePoint_3 S (γ + γ') X Y v = onePoint_3 S γ X Y v ⊞₂ onePoint_3 S γ' X Y v := by
  obtain ⟨-, setoidInProof_20, -⟩ := indepIff.1 hE
  simp only [onePoint_3, onePointSubfield_6]
  rw [addIdentity_255 S hγ hγ' le_rfl m.le_succ hE,
    S.addIdentity_39 hγ hγ' le_rfl (indepIff.1 (addGt_2 hE)).1, S.addIdentity_39 hγ hγ' le_rfl setoidInProof_20, unfoldEqInProof_2]

omit [W.IsDense] in
theorem onePoint_22 {P : W.M.F → Prop} (box : ∀ x y, P x → P y → P (x ⊞₂ y))
    (h : ∀ j ≤ m + 1, ∀ E, IsUniformLocal E → IsDeterminedBy E (pairVariables X Y) → P (S.G γ (m + 1) j E)) (v) :
    P (onePointSubfield S γ X Y v) ∧ P (onePoint_3 S γ X Y v) := by
  obtain ⟨eqvInProof_51, setoidInProof_20, -⟩ := indepIff.1 hE
  have top := h (m + 1) le_rfl
  have low := h m m.le_succ Y setoidInProof_20 fun _ _ e => congrArg Prod.snd e
  have tX := top X eqvInProof_51 fun _ _ e => congrArg Prod.fst e
  have algebraMapTrace := top Y setoidInProof_20 fun _ _ e => congrArg Prod.snd e
  have mvPowerSeries_4 := top _ (indepIff.1 (addGt_2 hE)).1 fun _ _ e => by
    simp only [pairVariables, Prod.mk.injEq] at e
    simp only [e.1, e.2]
  exact ⟨unfoldOnePoint tX (box _ _ mvPowerSeries_4 low) algebraMapTrace v, unfoldOnePoint (box _ _ tX low) mvPowerSeries_4 algebraMapTrace v⟩

theorem submoduleMatrixOnePoint (hγ : IsWindowRangeWeight p γ) (v) :
    IsFixedByStabilizer (pairVariables X Y) (onePointSubfield S γ X Y v) ∧ IsFixedByStabilizer (pairVariables X Y) (onePoint_3 S γ X Y v) :=
  onePoint_22 S hE (P := fun x => IsFixedByStabilizer (pairVariables X Y) x) (fun _ _ hx hy => (submoduleMatrixIsClosed _).1.box _ hx _ hy)
    (fun _ hj _ hEImpl f => ((S.eqvReflSubmoduleMatrix hγ hj).eqv.aevalEqU hEImpl).mono f) v

theorem matrixNonneg_22 (hγ : IsWindowRangeWeight p γ) {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u) (v) :
    0 ≤ conePairing u (onePointSubfield S γ X Y v) ∧ 0 ≤ conePairing u (onePoint_3 S γ X Y v) :=
  onePoint_22 S hE (P := fun x => 0 ≤ conePairing u x)
    (fun _ _ hx hy => (matrixBound_29 u).1.box _ hx _ hy)
    (fun _ hj _ hEImpl _ => matrixNonneg_12 S hγ hj hEImpl hu) v

theorem powLeMatrix_12 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (le : γ ≤ γ') :
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S γ X Y)) ^ 2 ≤
      conePairing (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S γ X Y)) (submoduleInProof_34 p (onePointZMod_3 p) (onePointSubfield S γ' X Y)) ∧
    radius (submoduleInProof_34 p (onePointZMod_3 p) (onePoint_3 S γ X Y)) ^ 2 ≤
      conePairing (submoduleInProof_34 p (onePointZMod_3 p) (onePoint_3 S γ X Y)) (submoduleInProof_34 p (onePointZMod_3 p) (onePoint_3 S γ' X Y)) := by
  have hd := hγ'.intermediateFieldGt hγ.1.1
  have sum : γ + (γ' - γ) = γ' := funext fun μ => add_tsub_cancel_of_le (le μ)
  refine ⟨powLeMatrix_7 p (r := onePointSubfield S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_,
    powLeMatrix_7 p (r := onePoint_3 S (γ' - γ) X Y) (fun v _ => ?_) fun v _ s => ?_⟩
  · rw [← addIdentity_193 S hE hγ hd, sum]
  · rw [matrixIdentity]
    exact (matrixNonneg_22 S hE hd ((submoduleMatrix_32 (fun v _ => (submoduleMatrixOnePoint S hE hγ v).1) s).impMono hE.1) v).1
  · rw [← onePointIdentity_25 S hE hγ hd, sum]
  · rw [matrixIdentity]
    exact (matrixNonneg_22 S hE hd ((submoduleMatrix_32 (fun v _ => (submoduleMatrixOnePoint S hE hγ v).2) s).impMono hE.1) v).2

private theorem zModIdentity_93 (hγ : IsWindowRangeWeight p γ) (s : ZMod p) :
    zMod_25 S γ X Y s = (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
      S.G γ (m + 1) (m + 1) Y) ⊞₂
      (S.G γ (m + 1) (m + 1) (fun ω => X ω + (s.val : ZMod (p ^ (m + 1))) * Y ω) ⊞₂
        S.G γ (m + 1) m Y) := by
  have sh := S.submoduleZMod_25 (i := 0) hγ le_rfl le_rfl (by omega) (s.val : ZMod (p ^ (m + 1))) X Y hE
  rw [pow_zero, one_mul] at sh
  simp only [zMod_25, zMod_38]
  rw [← sh]

theorem matrixEqAdd_13 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (s : ZMod p) :
    conePairing (zMod_25 S γ X Y s) (zMod_25 S γ' X Y s) = (8 * m + 5) * weightInner p γ γ' := by
  obtain ⟨powMemMem, setoidInProof_20, -⟩ := indepIff.1 (zModGt_39 hE s.val)
  obtain ⟨ℒ, flat, mem, supportIdentity⟩ := iciBound S (zModGt_39 hE s.val)
  have addBound_103 : ∀ {x y z w}, x ∈ ℒ → y ∈ ℒ → z ∈ ℒ → w ∈ ℒ →
      conePairing (x ⊞₂ y) (z ⊞₂ w) = conePairing x z + conePairing x w + conePairing y z + conePairing y w := by
    intro x y z w hx hy hz hw
    rw [flat.add _ hz _ hw _ (flat.box _ hx _ hy), matrixIdentity _ z, matrixIdentity _ w,
      flat.add _ hx _ hy _ hz, flat.add _ hx _ hy _ hw, matrixIdentity z, matrixIdentity z, matrixIdentity w, matrixIdentity w]
    ring
  obtain ⟨measureInProof_2, submoduleInProof_8⟩ := mem hγ le_rfl
  obtain ⟨-, matrixInProof_8⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [zModIdentity_93 S hE hγ, zModIdentity_93 S hE hγ', addBound_103 (flat.box _ measureInProof_2 _ submoduleInProof_8) (flat.box _ measureInProof_2 _ matrixInProof_8)
    (flat.box _ ma' _ mb') (flat.box _ ma' _ mc'), addBound_103 measureInProof_2 submoduleInProof_8 ma' mb', addBound_103 measureInProof_2 submoduleInProof_8 ma' mc',
    addBound_103 measureInProof_2 matrixInProof_8 ma' mb', addBound_103 measureInProof_2 matrixInProof_8 ma' mc', matrixIdentity (S.G γ _ _ Y), matrixIdentity (S.G γ _ m Y),
    supportIdentity hγ hγ' le_rfl le_rfl, supportIdentity hγ hγ' le_rfl m.le_succ, supportIdentity hγ' hγ le_rfl le_rfl,
    supportIdentity hγ' hγ le_rfl m.le_succ]
  have g := fun {j j' E} hj hj' (hEImpl : IsUniformLocal E) => S.gram γ γ' (m + 1) j j' E hγ hγ' hj hj' hEImpl
  simp only [PrimePowerFiltrationSystem.G, g le_rfl le_rfl powMemMem, g le_rfl le_rfl setoidInProof_20, g le_rfl m.le_succ setoidInProof_20,
    g m.le_succ le_rfl setoidInProof_20, g m.le_succ m.le_succ setoidInProof_20, min_self, min_eq_right m.le_succ,
    min_eq_left m.le_succ]
  push_cast
  ring

theorem zModEqAdd (hγ : IsWindowRangeWeight p γ) (s : ZMod p) : radius (zMod_25 S γ X Y s) ^ 2 = (8 * m + 5) * weightInner p γ γ := by
  rw [← matrixEqPow, matrixEqAdd_13 S hE hγ hγ s]

theorem distEqAdd_2 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (s : ZMod p) :
    dist (zMod_25 S γ X Y s) (zMod_25 S γ' X Y s) ^ 2 = (8 * m + 5) * hasSumGtSum p γ γ' := by
  have e := matrixEqAdd_13 S hE hγ hγ' s
  have n1 := zModEqAdd S hE hγ s
  have n2Impl := zModEqAdd S hE hγ' s
  rw [conePairing] at e
  rw [measurePrimeIdentity_3 hγ.1 hγ'.1]
  linarith

theorem zModIdentity_78 (hγ : IsWindowRangeWeight p γ) (hγ' : IsWindowRangeWeight p γ') (s : ZMod p) :
    zMod_25 S (γ + γ') X Y s = zMod_25 S γ X Y s ⊞₂ zMod_25 S γ' X Y s := by
  obtain ⟨powMemMem, setoidInProof_20, -⟩ := indepIff.1 (zModGt_39 hE s.val)
  obtain ⟨ℒ, flat, mem, -⟩ := iciBound S (zModGt_39 hE s.val)
  obtain ⟨measureInProof_2, submoduleInProof_8⟩ := mem hγ le_rfl
  obtain ⟨-, matrixInProof_8⟩ := mem hγ m.le_succ
  obtain ⟨ma', mb'⟩ := mem hγ' le_rfl
  obtain ⟨-, mc'⟩ := mem hγ' m.le_succ
  rw [zModIdentity_93 S hE (hγ.add hγ'), zModIdentity_93 S hE hγ, zModIdentity_93 S hE hγ', S.addIdentity_39 hγ hγ' le_rfl powMemMem,
    S.addIdentity_39 hγ hγ' le_rfl setoidInProof_20, S.addIdentity_39 (n := m + 1) hγ hγ' m.le_succ setoidInProof_20,
    elimBoxEq flat measureInProof_2 ma' submoduleInProof_8 mb', elimBoxEq flat measureInProof_2 ma' matrixInProof_8 mc']
  exact elimBoxEq flat (flat.box _ measureInProof_2 _ submoduleInProof_8) (flat.box _ ma' _ mb') (flat.box _ measureInProof_2 _ matrixInProof_8)
    (flat.box _ ma' _ mc')

theorem matrixBound_35 {ι : Type} {t : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ t, IsWindowRangeWeight p (f i))
    (s : ZMod p) (u : W.M.F) :
    ∑ i ∈ t, conePairing u (zMod_25 S (f i) X Y s) ≤ conePairing u (zMod_25 S (∑ i ∈ t, f i) X Y s) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := zModEqAdd S hE IsWindowRangeWeight.aevalIff s
    rw [valueEqZero_149, mul_zero, sq_eq_zero_iff, radius, dist_eq_zero] at this
    simp [this, conePairing, radius]
  | insert a t ha ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha, zModIdentity_78 S hE hf.1 (IsWindowRangeWeight.mprInProof hf.2)]
    linarith [ih hf.2, matrixBound u (zMod_25 S (f a) X Y s) (zMod_25 S (∑ i ∈ t, f i) X Y s)]

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.PrimePowerModules.IncludeFinTwoArrowEquivTheory
