module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.ResidueBoxFamilies.UniformVariables.ActGt
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

section Lemmas

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ']
  [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ)

omit [Fintype σ] [DecidableEq σ] in
private theorem boxGtInr {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : MixedSampleSpace → Box fun a : σ' => q (d (Sum.inl a))} (hX : IsUniformLocal X) :
    ∃ U : MixedSampleSpace → Box (fun b : σ'' => q (d (Sum.inr b))), IsUniformLocal (pairVariables X U) := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  obtain ⟨U, hU, hind⟩ := isRatLeSqrt (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  exact ⟨U, indepIff.2 ⟨hX, hU, hind.symm⟩⟩

private theorem boxInr {q : σ → ℕ} [∀ α, NeZero (q α)] {y y' : FamImpl w (Box q)} {e : ℝ}
    (h : CondSuccCondition y y' e) : CondSuccCondition (famZMod_12 d y) (famZMod_12 d y') e := by
  intro X hX
  obtain ⟨U, hU⟩ := boxGtInr d hX
  have hV : IsUniformLocal fun o => boxInProof_19 d (pairVariables X U o) := comapGt (boxInProof_15 d) _ hU
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  show dist ((push _).Y X) ((push _).Y X) ≤ e
  rw [pushIdentity _ X U hU, pushIdentity _ X U hU]
  exact (MatrixTranslateIsSymmPhaseCases.distBound_34 _ _ _).trans (h _ hV)

private theorem famIdentity_2 {q : σ → ℕ} [∀ α, NeZero (q α)] (F : ∀ α, FamImpl w (ZMod (q α)))
    (X : MixedSampleSpace → Box fun a : σ' => q (d (Sum.inl a))) (hX : IsUniformLocal X) :
    (famZMod_12 d (FamImpl.productSubmodules F)).Y X = (FamImpl.productSubmodules fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU⟩ := boxGtInr d hX
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have evalInProof_31 := indepIff.1 hU
  set V : MixedSampleSpace → Box q := fun o => boxInProof_19 d (pairVariables X U o) with hVdef
  have hV : IsUniformLocal V := comapGt (boxInProof_15 d) _ hU
  obtain ⟨hZImpl, overIndep_2⟩ := iffCardSubmoduleIndep.1 (show IsUniformLocal fun ω α => V ω α from hV)
  have hcKImpl : ∀ a, (fun o => V o (d (Sum.inl a))) = fun o => X o a := by
    intro a; funext o; simp [hVdef, boxInProof_19, pairVariables]
  have hComputableGt : ∀ b, (fun o => V o (d (Sum.inr b))) = fun o => U o b := by
    intro b; funext o; simp [hVdef, boxInProof_19, pairVariables]
  set x : σ → w.A.M.F := fun α => (F α).Y fun o => V o α with hxdef
  have hxNImpl : ∀ α, IsPolarToInvariants (x α) ∧ IsFixedByStabilizer (fun o => V o α) (x α) := fun α =>
    ⟨matrixCondition_4 w.A.prod ((F α).mean _ (hZImpl α)), (F α).fix _ (hZImpl α)⟩
  obtain ⟨K, hK, hxK, hKN⟩ := matrixConditionMembership overIndep_2 hxNImpl
  let eK : σ' ↪ σ := ⟨fun a => d (Sum.inl a), fun a b h => Sum.inl_injective (d.injective h)⟩
  let eD : σ'' ↪ σ := ⟨fun b => d (Sum.inr b), fun a b h => Sum.inr_injective (d.injective h)⟩
  have huniv : (Finset.univ : Finset σ) = Finset.univ.map eK ∪ Finset.univ.map eD := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hdisj : Disjoint (Finset.univ.map eK) (Finset.univ.map eD) := by
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact Sum.inr_ne_inl (d.injective hb)
  have hsplit : boxSum Finset.univ x =
      boxSum Finset.univ (fun a => x (d (Sum.inl a))) ⊞₂ boxSum Finset.univ (fun b => x (d (Sum.inr b))) := by
    rw [huniv, spanIdentity_58 hK hdisj (fun i _ => hxK i), spanIdentity_68 hK eK _ (fun i _ => hxK i),
      spanIdentity_68 hK eD _ (fun i _ => hxK i)]
    rfl
  have hA : ∀ a, x (d (Sum.inl a)) = (F (d (Sum.inl a))).Y fun o => X o a := by
    intro a; simp only [hxdef]; rw [hcKImpl a]
  have hB : ∀ b, x (d (Sum.inr b)) = (F (d (Sum.inr b))).Y fun o => U o b := by
    intro b; simp only [hxdef]; rw [hComputableGt b]
  have hSubmoduleMatrixEqBy : IsFixedByStabilizer X (boxSum Finset.univ fun a => x (d (Sum.inl a))) := by
    refine (submoduleMatrixIsClosed X).1.spanInProof fun a _ => ?_
    have hu : IsUniformLocal fun o => X o a := by have := hZImpl (d (Sum.inl a)); rwa [hcKImpl a] at this
    rw [hA a]
    exact IsFixedByStabilizer.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hSubmoduleMatrixEqBy_2 : IsFixedByStabilizer U (boxSum Finset.univ fun b => x (d (Sum.inr b))) := by
    refine (submoduleMatrixIsClosed U).1.spanInProof fun b _ => ?_
    have hu : IsUniformLocal fun o => U o b := by have := hZImpl (d (Sum.inr b)); rwa [hComputableGt b] at this
    rw [hB b]
    exact IsFixedByStabilizer.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hNB : IsPolarToInvariants (boxSum Finset.univ fun b => x (d (Sum.inr b))) :=
    hKN _ (spanMemK hK _ fun b _ => hxK _)
  have hpushImpl : (famZMod_12 d (FamImpl.productSubmodules F)).Y X = projFixedByStabilizer X (boxSum Finset.univ x) := by
    show (push _).Y X = _
    rw [pushIdentity _ X U hU]
    rfl
  rw [hpushImpl, hsplit, boxMidIdentityEq, projectionToBaseCongrMatrixEq evalInProof_31.2.2.symm (fun ω ω' he => he) hNB hSubmoduleMatrixEqBy_2 hSubmoduleMatrixEqBy,
    ENNRealIsDenseTheory.uIdentity_4 hSubmoduleMatrixEqBy]
  show _ = boxSum Finset.univ _
  exact spanIdentity fun a _ => hA a

private theorem zModGtInl {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] (F : ∀ α, FamImpl w (ZMod (Q α)))
    {y : FamImpl w (Box q)} {δ : ℝ} (h : Le zMod_2 (FamImpl.productSubmodules F) y δ) :
    Le zMod_2 (FamImpl.productSubmodules fun a => F (d (Sum.inl a))) (famZMod_12 d y) δ := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have : Nonempty (Box fun b : σ'' => Q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  let eQImpl : (Box fun a : σ' => Q (d (Sum.inl a))) × (Box fun b : σ'' => Q (d (Sum.inr b))) ≃ Box Q :=
    { toFun := boxInProof_19 d
      invFun := fun V => (fun a => V (d (Sum.inl a)), fun b => V (d (Sum.inr b)))
      left_inv := fun p => by
        ext a
        · simp [boxInProof_19]
        · simp [boxInProof_19]
      right_inv := fun V => by
        funext α
        obtain ⟨i, rfl⟩ := d.surjective α
        rcases i with a | b <;> simp [boxInProof_19] }
  have h1 := actGt h (boxInProof_15 d (q := q))
  have h2 := actGt_3 h1 eQImpl
  have hb : ∀ r : Box fun a : σ' => q (d (Sum.inl a)),
      Function.Bijective fun a : Box (fun a : σ' => Q (d (Sum.inl a))) => zMod_2 a r := by
    intro r
    refine ⟨fun a b hab => ?_, fun c => ⟨fun α => c α - ((r α).val : ZMod _), ?_⟩⟩
    · funext α
      have := congrFun hab α
      simpa [zMod_2] using this
    · funext α
      simp [zMod_2]
  have h3 := pushInProof_4 (hMap_290 := zMod_2) hb (fun p r => by
    funext a
    simp [eQImpl, boxInProof_19, zMod_2]) h2
  have hn : CondSuccCondition (push (comapSubmodule eQImpl (FamilyOperations.uniqueApplySymmApply eQImpl) (FamImpl.productSubmodules F))) (FamImpl.productSubmodules fun a => F (d (Sum.inl a))) 0 := by
    intro X hX
    rw [show (push (comapSubmodule eQImpl (FamilyOperations.uniqueApplySymmApply eQImpl) (FamImpl.productSubmodules F))).Y X = (famZMod_12 d (FamImpl.productSubmodules F)).Y X from rfl,
      famIdentity_2 d F X hX, dist_self]
  have h4 := actInProof_3 h3 hn
  rw [mul_zero, add_zero] at h4
  exact h4

private theorem zModGt_90 {sc : UltrafilterTendstoAtTopRepData} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {y : FamImpl w (Box q)} {δ : ℝ} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    (hJdImpl : ∀ b, Nonempty (w.AtTopMeasureCondition sc (Q (d (Sum.inr b))) (p (d (Sum.inr b)))))
    (hA : ∀ J : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α), Le zMod_2 (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) y δ)
    (ContinuousFderivCondition : σ' → ℕ) [∀ a, NeZero (ContinuousFderivCondition a)] (hQ : ∀ a, Q (d (Sum.inl a)) = ContinuousFderivCondition a)
    (J' : ∀ a, w.AtTopMeasureCondition sc (ContinuousFderivCondition a) (p (d (Sum.inl a)))) :
    Le zMod_2 (FamImpl.productSubmodules fun a => (J' a).toNeZeroSubmoduleZModDigitsData.toFamImpl) (famZMod_12 d y) δ := by
  obtain rfl : (fun a => Q (d (Sum.inl a))) = ContinuousFderivCondition := funext hQ
  let G : ∀ i : σ' ⊕ σ'', w.AtTopMeasureCondition sc (Q (d i)) (p (d i)) := fun i => match i with
    | Sum.inl a => J' a
    | Sum.inr b => Classical.choice (hJdImpl b)
  let J := Equiv.piCongrLeft (fun α => w.AtTopMeasureCondition sc (Q α) (p α)) d G
  have hJImpl : ∀ a, J (d (Sum.inl a)) = J' a := fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h := zModGtInl d (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (hA J)
  simp only [hJImpl] at h
  exact h

private theorem monicIffSum {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : ℕ} (hq : 0 < q) {lo U : ℝ}
    (hLogLeU : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h3 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans this (le_trans (by norm_num : (3 : ℝ) ≤ 10) (h3.trans hT))
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1Impl
  have haq : (q : ℝ) * T ^ 10 = Real.exp (Real.log q + 10 * Real.log T) := by
    rw [Real.exp_add, Real.exp_log hq0Impl, show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num,
      Real.exp_nat_mul, Real.exp_log hT0Impl]
  have he2Impl : (2 : ℝ) ≤ Real.exp (20 * Real.log T) := by
    have := Real.add_one_le_exp (20 * Real.log T)
    linarith
  have hExpEqBy : (2 : ℝ) ≤ Real.exp (30 * Real.log T) := by
    have := Real.add_one_le_exp (30 * Real.log T)
    linarith
  set M : ℝ := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hM0Impl : 0 < M := lt_of_lt_of_le (Real.exp_pos lo) (le_max_right _ _)
  have ha1Impl : (q : ℝ) * T ^ 10 + 1 ≤ Real.exp U := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * T ^ 10 := by
      have : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num) (by norm_num)).trans hT))
      nlinarith
    have h2 : (q : ℝ) * T ^ 10 * Real.exp (20 * Real.log T) ≤ Real.exp U := by
      rw [haq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hb1 : Real.exp lo + 1 ≤ Real.exp U := by
    have h1 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (U - 30 * Real.log T) := Real.one_le_exp (by linarith)
    have h3 : Real.exp (U - 30 * Real.log T) * Real.exp (30 * Real.log T) = Real.exp U := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hM1 : M + 1 ≤ Real.exp U := by
    rcases max_cases ((q : ℝ) * T ^ 10) (Real.exp lo) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hM, h] <;> assumption
  refine ⟨⌈M⌉₊, Nat.ceil_pos.2 hM0Impl, (le_max_left _ _).trans (Nat.le_ceil M), ?_, ?_⟩
  · have hc : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil M)
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos lo) hc)]
    exact hc
  · have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.2 hM0Impl
    rw [Real.log_le_iff_le_exp hc0]
    exact (Nat.ceil_lt_add_one hM0Impl.le).le.trans hM1

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
private theorem neZeroLeLog_2 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)] {lo U : ℝ}
    (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) (ContinuousFderivCondition : σ' → ℕ)
    (hValuePos_51 : ∀ a, 0 < ContinuousFderivCondition a)
    (hCoeffMembership : ∀ a, (q (d (Sum.inl a)) : ℝ) * T ^ 10 ≤ ContinuousFderivCondition a ∧ lo ≤ Real.log (ContinuousFderivCondition a) ∧ Real.log (ContinuousFderivCondition a) ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, 0 < Q α) ∧ (∀ a, Q (d (Sum.inl a)) = ContinuousFderivCondition a) ∧
      ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := by
  choose mvPowerSeries_6 hNatDegreeLeN_2 using fun b : σ'' =>
    monicIffSum hT (Nat.pos_of_neZero (q (d (Sum.inr b)))) (hLogLeU (d (Sum.inr b))) hlo
  refine ⟨fun α => Sum.elim ContinuousFderivCondition mvPowerSeries_6 (d.symm α), fun α => ?_, fun a => by simp, fun α => ?_⟩
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using hValuePos_51 a
    · simpa using (hNatDegreeLeN_2 b).1
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using hCoeffMembership a
    · simpa using (hNatDegreeLeN_2 b).2

private theorem sqrtBound_61 {a b e : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (he : 0 ≤ e) (x : ℝ) :
    x * Real.sqrt a ≤ (x * Real.sqrt (a / b) + e) * Real.sqrt b := by
  have hsbImpl : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    rw [Real.sqrt_div' a hb.le, div_mul_cancel₀ _ hsbImpl.ne']
  have : (x * Real.sqrt (a / b) + e) * Real.sqrt b = x * Real.sqrt a + e * Real.sqrt b := by
    rw [add_mul, mul_assoc, h]
  rw [this]
  have : 0 ≤ e * Real.sqrt b := mul_nonneg he hsbImpl.le
  linarith

end Lemmas

theorem existsMatrixNeZero_2 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 < Fintype.card σ' →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (fun a => P (d (Sum.inl a))) (fun a => q (d (Sum.inl a))) (D + S₁ ^ 6 * Real.log S)
          (R + realInProof_39) (o + 2 * realInProof_39) (ε * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc),
        s'.y = famZMod_12 d s.y ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η fun a => P (d (Sum.inl a))) s'.y lo (U - 10 * Real.log sc.T)
            (δ * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 σ' σ'' _ _ _ _ d hT _ hSup epInProof_3 _ _ _ _ hr hR _
    hD hLogLeU realInProof_4 _ _ hσ' s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by simpa using realInProof_4
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 0 ≤ Real.log sc.T :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have ho : 0 ≤ o₁ sc := Real.rpow_nonneg hT0Impl.le _
  have hCardIdentity_170 : (0 : ℝ) < Fintype.card σ' := by exact_mod_cast hσ'
  have hRevIdentity : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hr.hPowBound_6
  have hS : (0 : ℝ) ≤ S := le_trans (by norm_num) hr.hPowLeS
  refine ⟨⟨fun a => s.ζ (d (Sum.inl a)), fun a => s.good (d (Sum.inl a)), famZMod_12 d s.y, ?_, ?_⟩, rfl, ?_⟩
  · have hR' : R ≤ S₁ := by linarith
    have hD' : D ≤ S / 10 ^ 9 :=
      hD.trans (div_le_div_of_nonneg_left hS (by norm_num) (by norm_num))
    exact rationalPointPush hr hR' hD' (rationalPointComapSubmodule _ s.rat)
  · intro X hX
    have h1 := boxInr d s.isOpenMemTarget X hX
    rw [famIdentity_2 d (fun α => (s.ζ α).toFamImpl) X hX] at h1
    exact h1.trans (sqrtBound_61 hRevIdentity hCardIdentity_170 ho ε)
  · intro δ hA Q' _ hQ' differentiableOnEqExp J'
    obtain ⟨Q, hAevalGtElim, hCoeffMembership, hQ⟩ := neZeroLeLog_2 d hT.1 hLogLeU hlo Q' (fun a => Nat.pos_of_neZero (Q' a))
      (fun a => ⟨hQ' a, (differentiableOnEqExp a).1, (differentiableOnEqExp a).2.trans (by linarith)⟩)
    have : ∀ α, NeZero (Q α) := fun α => ⟨(hAevalGtElim α).ne'⟩
    have hJdImpl : ∀ b, Nonempty (w.AtTopMeasureCondition sc (Q (d (Sum.inr b))) (ofApply h η P (d (Sum.inr b)))) := fun b =>
      (hSup _ (epInProof_3 (d (Sum.inr b)))).1 _ (hQ _).2.1 ((hQ _).2.2.trans (by linarith))
    have hA' : ∀ J : ∀ α, w.AtTopMeasureCondition sc (Q α) (ofApply h η P α),
        Le zMod_2 (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s.y (δ * Real.sqrt (Fintype.card σ)) :=
      fun J => hA Q (fun α => (hQ α).1) (fun α => (hQ α).2) J
    exact actInProof (zModGt_90 d Q hJdImpl hA' Q' hCoeffMembership J') (sqrtBound_61 hRevIdentity hCardIdentity_170 ho δ)

end ArtinLSeries.BoxShearEstimates
