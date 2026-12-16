import P.MixedShimuraVarieties.CutOutByForms.FinSuccEquivSubfield
import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.A
open SiegelModularVarieties MvPolynomial SiegelOptimalBounds SiegelOptimalBounds.U.SubringContainsSpecialLinear_4
open OptimalSubvarieties.ThetaGaloisOrbits (ht rtImpl)

theorem ncardBound_17 {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) {b : ℕ} (h : ∀ a ∈ s, (f a).ncard ≤ b) :
    (⋃ a ∈ s, f a).ncard ≤ s.ncard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha hs ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem ha hs, add_mul, one_mul, add_comm]
    exact (Set.ncard_union_le _ _).trans (add_le_add (h _ (.inl rfl)) (ih fun a m => h a (.inr m)))

theorem solve {Z x : ℝ} {a m β : ℕ} (hZImpl : 2 ≤ Z) (hm : 0 < m) (h : Z ^ (2 * m * (4 * a * m + β + 1)) < x) :
    (Z + a * Real.log (x + β)) ^ m < x := by
  have x1 : 1 ≤ x := (one_le_pow₀ (by linarith)).trans h.le
  obtain ⟨r, tendstoGtAtTop, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ (2 * m) = x :=
    ⟨x ^ (((2 * m : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  rw [mul_comm, pow_mul] at h
  have h1 := lt_of_pow_lt_pow_left₀ _ tendstoGtAtTop h
  have h2 : ((4 * a * m + β : ℕ) : ℝ) + 1 ≤ Z ^ (4 * a * m + β) :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two hZImpl _)
  push_cast at h2
  have p1 : (0 : ℝ) ≤ 4 * a * m := by positivity
  have p2 : (0 : ℝ) ≤ β := by positivity
  have h3 : Z + 4 * a * m + β < r := by rw [pow_succ] at h1; nlinarith
  have h4 : r ≤ r ^ (2 * m) := le_self_pow₀ (by linarith) (by omega)
  have h5 : Real.log (r ^ (2 * m) + β) ≤ (2 * m : ℕ) * (2 * r) := by
    refine (Real.log_le_log (by linarith) (y := (2 * r) ^ (2 * m)) ?_).trans ?_
    · have : (2 : ℝ) ≤ 2 ^ (2 * m) := le_self_pow₀ one_le_two (by omega)
      rw [mul_pow]; nlinarith
    · rw [Real.log_pow]; gcongr; exact Real.log_le_self (by linarith)
  rw [pow_mul] at h5 x1 ⊢
  have := Real.log_nonneg (show 1 ≤ (r ^ 2) ^ m + β by linarith)
  refine pow_lt_pow_left₀ ?_ (by positivity) hm.ne'
  have h6Impl := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg a)
  push_cast at h6Impl
  nlinarith

theorem NumberFieldFinrankCondition_4.aIdentity {ι : Type} [Fintype ι] {a : ι → ℂ} {d : ℕ} {H : ℝ} (h : NumberFieldFinrankCondition_4 a d H) : (2 : ℝ) ≤ d + H + 2 := by
  obtain ⟨k, _, y, -, -, h⟩ := h
  have : 0 ≤ ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]
theorem NumberFieldFinrankCondition_4.logGtRec {μ : ℕ} {a : Fin μ → ℂ} {d : ℕ} {H : ℝ} (h : NumberFieldFinrankCondition_4 a d H) (t : ℕ) :
    NumberFieldFinrankCondition_4 (Fin.cons (t : ℂ) a : Fin (μ + 1) → ℂ) d (H + Real.log t) := by
  obtain ⟨k, _, y, h1, h2, h3⟩ := h
  refine ⟨k, ‹_›, Fin.cons t y, h1, fun i => by refine Fin.cases (by simp) h2 i, ?_⟩
  have := Height.logHeight₁_sum_le (Finset.range t) fun _ => (1 : k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one, mul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  rw [ht, Fin.sum_univ_succ, add_div, add_comm]
  exact add_le_add h3 (div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.log_natCast_nonneg t) (this.trans_eq (mul_comm _ _)))

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem mvPolynomialCastRingHom_2 {μ : Type} [Fintype μ] {R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)} (h : MatrixAttributeFromColsData R 𝒢) (K : Subfield ℂ) (a : μ → K) :
    MvPolynomialEvalCondition_5 Y θ K R (ZModTailDistSigData Y θ 𝒢 fun i => (a i : ℂ)) := by
  let φ : MvPolynomial (μ ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ K := aeval (Sum.elim (fun i => C (a i)) X)
  have ev : ∀ (x : κ → ℂ) F, eval x (map (algebraMap K ℂ) (φ F)) = aeval (Sum.elim (fun i => (a i : ℂ)) x) F := fun x F => by
    rw [eval_map, ← aeval_def]
    exact (comp_aeval_apply _ (aeval x : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.toIntAlgHom F).trans
      (congrArg (aeval · F) (_root_.funext fun o => by cases o <;> simp <;> rfl))
  refine ⟨(fun F => map (algebraMap K ℂ) (φ F)) '' 𝒢, Set.forall_mem_image.2 fun F hF => ⟨?_, fun m => by
    rw [coeff_map]; exact Subtype.coe_prop _⟩, by simp only [ZModTailDistSigData, Set.forall_mem_image, ev]⟩
  obtain ⟨h1, k, h2⟩ := h F hF
  have dg : F.totalDegree ≤ R := (Finset.sup_mono (support_map_of_injective F (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
    (valuationSubringOver.totalDegreeLeD_2 (P := map (algebraMap ℤ ℂ) F) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 t ρ u v)
  refine ⟨min k R, min_le_right _ _, IsHomogeneous.map ?_ _⟩
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have e : ∑ i, m (.inr i) = k := by
    rw [← h2 (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  have l := (le_totalDegree hm).trans dg
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, e] at l
  rw [min_eq_left (by omega), aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← e]
  simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, MvPolynomial.algebraMap_apply]
  exact ((IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow i _).C_mul _).C_mul _

set_option maxHeartbeats 1600000 in
theorem all (fx : subgroupRingAut) (ext : IntegralClosureBounds.PtsMatrixCondition) : ModelSpecCondition_3 := by
  intro A κ _ Y θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ R c finsuppAntidiagIffDegree hS hR hn hc hY ex mono deg pt
  classical
  obtain ⟨n1, n2Impl, -, powBoundInProof_3, addLePow⟩ := fx.submoduleMatrix_13 A Y _ (fx.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1
  obtain ⟨⟨-, topIdentity_2⟩, p3Impl, -⟩ := fx.subIff_5 _ _ _ _ _ _ _ _ _ finsuppAntidiagIffDegree hS
  have matrixInProof_10 : IsAlgClosed F.AlgebraicNumbersImpl := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have qc : (F.AlgebraicNumbersImpl : Set ℂ).Countable := Algebraic.countable ℚ ℂ |>.mono fun x h => mem_algebraicClosure_iff.1 h
  have detLaw := (hS.sub Y hS.top).2
  have differentiableOnGtEval_2 : ∀ {W S}, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S → F.defect Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra W = F.dim Y (F.isHomogeneousIdentity θ) S - F.dim Y (F.isHomogeneousIdentity θ) W :=
    fun {W S} h => by
      have : IsLeast {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ F.dim Y (F.isHomogeneousIdentity θ) S = n} (F.dim Y (F.isHomogeneousIdentity θ) S) := ⟨⟨S, h.1.1, h.1.2, rfl⟩, by
        rintro _ ⟨T, a, b, rfl⟩; exact powBoundInProof_3 _ _ (h.2 ⟨a, b⟩)⟩
      rw [F.defect, this.csInf_eq]
  have isoPhiReplace : ∀ {W T}, F.Subvariety Y (F.isHomogeneousIdentity θ) W → subMembershipSubalgebra T → W ⊆ T →
      F.defect Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra W ≤ F.dim Y (F.isHomogeneousIdentity θ) T - F.dim Y (F.isHomogeneousIdentity θ) W := fun a b c => by
    obtain ⟨S, h⟩ := topIdentity_2 _ a
    have := powBoundInProof_3 _ _ (h.2 ⟨b, c⟩)
    rw [differentiableOnGtEval_2 h]; omega
  have factorialBound : ∀ (P : Set A → Prop) W, P W → (∀ W, P W → F.Subvariety Y (F.isHomogeneousIdentity θ) W) → ∃ W', P W' ∧ ∀ W'', P W'' → ¬ W' ⊂ W'' :=
    fun P W h s => by
      have valuationLePow : BddAbove {n | ∃ W, P W ∧ F.dim Y (F.isHomogeneousIdentity θ) W = n} := ⟨F.dim Y (F.isHomogeneousIdentity θ) Y, by
        rintro _ ⟨W, w, rfl⟩; exact powBoundInProof_3 _ _ (by obtain ⟨T, -, e⟩ := (s W w).1; exact fun _ h => (e.le h).1)⟩
      obtain ⟨W', w, e⟩ := Nat.sSup_mem (by exact ⟨_, W, h, rfl⟩) valuationLePow
      exact ⟨W', w, fun W'' a b => ((addLePow _ (s _ w)).2 _ (s _ a) b).not_ge (e ▸ le_csSup valuationLePow ⟨_, a, rfl⟩)⟩
  have hInterIdentity_2 : ∀ {V W S}, F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra V W → IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S → affineHeightIdeal Y θ (V ∩ S) W := fun h l =>
    ⟨⟨h.1, Set.subset_inter h.2.1 l.1.2⟩, fun W' a b => by_contra fun z => by
      have k1Impl := h.2.2 W' a.1 ⟨b, z⟩ fun _ m => (a.2 m).1
      have k2Impl := isoPhiReplace a.1 l.1.1 fun _ m => (a.2 m).2
      have k3 := (addLePow _ h.1).2 _ a.1 ⟨b, z⟩
      rw [differentiableOnGtEval_2 l] at k1Impl; omega⟩
  have c0 : 65536 ≤ c := le_trans hR hc
  have mvPolynomialInProof := powBoundInProof_343 (Fintype.card κ)
  have hE := cardInProof_33 fx finsuppAntidiagIffDegree (hS.sub Y hS.top).1 (le_trans (by omega) (Nat.le_self_pow (show c ≠ 0 by omega) (c + 2)))
    ((deg c).2 Y hS.top hY)
  have bkImpl : Le 5 c (kkImpl (Fintype.card κ)) := by
    have := hn.trans hc
    exact Le.mul (Le.pow .ackBound (Le.mul (Le.add (.subInProof_2 this) .ackBound) (Le.add (.subInProof_2 this) .ackBound)))
      (Le.pow (Le.add (.subInProof_2 this) .ackBound) .ackBound)
  have isUnitComap := fun W => @univCard A κ _ Y θ 𝒯 fx finsuppAntidiagIffDegree W
  have co := fun δ => @ncardCard_2 A κ _ Y θ 𝒯 fx finsuppAntidiagIffDegree _ δ hE
  have sl := fun W => @slice A κ _ Y θ 𝒯 fx ext finsuppAntidiagIffDegree detLaw W
  obtain ⟨β, hMatrixGtIdentity_2, hAevalEqDFunLike, hCardEqPolynomialIdentity⟩ : ∃ β, Le 9 c β ∧ ((c + 2) ^ c) ^ kkImpl (Fintype.card κ) + 1 ≤ β ∧ c + 2 ≤ β :=
    ⟨_ + (c + 2), Le.add (Le.add (Le.pow (Le.pow (Le.add (.subInProof_2 le_rfl) .ackBound) (.subInProof_2 le_rfl)) bkImpl.mono) .ackBound)
      (Le.add (.subInProof_2 le_rfl) .ackBound), Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  generalize ((c + 2) ^ c) ^ kkImpl (Fintype.card κ) = b at co hAevalEqDFunLike
  generalize kkImpl (Fintype.card κ) = k at mvPolynomialInProof bkImpl isUnitComap co sl
  have k1Impl : k ≠ 0 := by rintro rfl; simp at mvPolynomialInProof
  have existsMatrixFinrank : ∀ {u}, β ≤ u → β ≤ u ^ k := fun h => h.trans (Nat.le_self_pow k1Impl _)
  have ub : ∀ N, β ≤ (N + β) ^ c ∧ (N + 2) ^ c ≤ (N + β) ^ c := fun N =>
    ⟨(Nat.le_add_left _ _).trans (Nat.le_self_pow (by omega) _), Nat.pow_le_pow_left (by omega) _⟩
  have mvPolynomialLePow_5 : ∀ {V}, MvPolynomialEvalCondition_5 Y θ Set.univ R V → ∀ N, let 𝒞 := ⋃ T ∈ {S | subMembershipSubalgebra S ∧ EncArrTopEncData S N}, {W | affineHeightIdeal Y θ (V ∩ T) W}
      𝒞.Finite ∧ 𝒞.ncard ≤ (N + β) ^ c * (((N + β) ^ c) ^ k) ^ k ∧
        ∀ W ∈ 𝒞, F.Subvariety Y (F.isHomogeneousIdentity θ) W ∧ MvPolynomialUnivCondition θ (F.dim Y (F.isHomogeneousIdentity θ) W) ((((N + β) ^ c) ^ k) ^ k) W := fun {V} hV N => by
    have u := ub N
    have := existsMatrixFinrank u.1
    have h := fun T (h : T ∈ {S | subMembershipSubalgebra S ∧ EncArrTopEncData S N}) => co _ (by omega) (by omega) (univInProof_10 (univInProof_2 hV (by omega))
      (isUnitComap T (hS.sub T h.1).1 (by omega) (MvPolynomialUnivCondition.mono ((deg N).2 T h.1 h.2) u.2)))
    refine ⟨(hS.fin N).biUnion fun T h => (n2Impl _ (n1 _ _ (hV.nontrivialTensorProduct subset_rfl) (hS.sub T h.1).1.1)).1,
      (ncardBound_17 (hS.fin N) _ fun T t => (h T t).1).trans (Nat.mul_le_mul_right _ ((deg N).1.trans u.2)), fun W hW => ?_⟩
    obtain ⟨T, t, w⟩ := Set.mem_iUnion₂.1 hW
    exact ⟨w.1.1, (h T t).2 W w⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 8 * (c * (k * k * k * k * 4)) + 2 * β + 2 + c := ⟨_, rfl⟩
  have main : ∀ i μ, μ + i ≤ E 1 R → ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), MatrixAttributeFromColsData R 𝒢 → ∀ a d (H : ℝ), NumberFieldFinrankCondition_4 a d H →
      Module.finrank ℂ (Submodule.span ℂ (θ '' ZModTailDistSigData Y θ 𝒢 a)) < i → ∀ W S, F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra (ZModTailDistSigData Y θ 𝒢 a) W →
      IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S → ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ γ ^ 3 ^ i ∧ EncArrTopEncData S N := by
    intro i
    induction i with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ i ih =>
    intro μ hμ 𝒢 h𝒢 a d H ha hi W S hW hl
    have DerivationMvPowerSeriesCondition := NumberFieldFinrankCondition_4.aIdentity ha
    have hValuePos_30 : 0 < γ := by omega
    obtain hw | ⟨w, hw⟩ : F.dim Y (F.isHomogeneousIdentity θ) W = 0 ∨ ∃ w, F.dim Y (F.isHomogeneousIdentity θ) W = w + 1 :=
      (Nat.eq_zero_or_pos _).imp id fun h => ⟨_, (Nat.sub_add_cancel h).symm⟩
    · obtain ⟨T, t1, t2⟩ := (mvPolynomialCastRingHom_2 (Y := Y) (θ := θ) h𝒢 F.AlgebraicNumbersImpl fun i => ⟨a i, by
        obtain ⟨k, _, y, -, e, -⟩ := ha
        exact mem_algebraicClosure_iff.2 (e i ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap)⟩).nontrivialTensorProduct subset_rfl
      obtain ⟨p, hp, hg⟩ := (fx.binaryPolynomial _ _ _ _ _ finsuppAntidiagIffDegree).1 W _ hW.1 qc
      have pYImpl := (hg hp).1
      obtain ⟨l1, l2Impl⟩ := (fx.binaryPolynomial _ _ _ _ _ finsuppAntidiagIffDegree).2 detLaw _ matrixInProof_10 p pYImpl
      obtain ⟨expLeNorm, logLeMul⟩ := p3Impl _ matrixInProof_10 p pYImpl
      have e : W = F.detLog Y θ F.AlgebraicNumbersImpl p := by_contra fun z => by
        have k1Impl := hW.2.2 _ l1 (hg.ssubset_of_ne z) fun τ h => t2.ge ⟨h.1, fun f m => h.2 f (t1 m) ((t2.le (hW.2.1 hp)).2 f m)⟩
        have k2Impl := (addLePow _ hW.1).2 _ l1 (hg.ssubset_of_ne z)
        rw [logLeMul W hp hg, logLeMul _ (hg hp) subset_rfl] at k1Impl; omega
      obtain rfl : S = sp p := (hl.2 ⟨(hS.least p pYImpl).1.1, hg.trans expLeNorm⟩).antisymm ((hS.least p pYImpl).2 ⟨hl.1.1, hl.1.2 hp⟩)
      obtain ⟨N, a1, a2⟩ := pt μ ((Nat.le_add_right _ _).trans hμ) 𝒢 (fun F m => ⟨matrixInProof_46 (h𝒢 F m).1 (rBound 1 R), (h𝒢 F m).2⟩)
        a d H ha p (hW.2.1 hp) (fun i => by
          by_cases z : θ p i.2 = 0
          · simp only [rtImpl, z, div_zero]; exact isAlgebraic_zero
          by_contra u
          have := ((l2Impl i.2 z).2 1).2 ⟨fun _ => i.1, algebraicIndependent_unique_type_iff.2
            (Transcendental.algebraicClosure u)⟩
          rw [← e, hw] at this; omega) (by
          rintro ⟨W', w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩
          obtain ⟨U, u1, primrecGtUnpair⟩ := (n2Impl _ (n1 _ _ hW.1.1 w1Impl.1)).2.le ⟨hp, w2Impl⟩
          have wittVector : W ⊆ U := by_contra fun z => by
            have := (addLePow _ u1.1.1).2 _ hW.1 ⟨fun _ m => (u1.1.2 m).1, z⟩
            omega
          have k1Impl := hW.2.2 W' w1Impl ⟨fun _ m => (u1.1.2 (wittVector m)).2, fun z => by have := powBoundInProof_3 _ _ z; omega⟩ submoduleExpSym
          obtain ⟨q, hq, hg'⟩ := (fx.binaryPolynomial _ _ _ _ _ finsuppAntidiagIffDegree).1 W' _ w1Impl qc
          have := hValuationEqMax q hq
          rw [logLeMul W hp hg, (p3Impl _ matrixInProof_10 q (hg' hq).1).2 W' hq hg'] at k1Impl; omega)
      exact ⟨N, a1.trans (pow_le_pow_right₀ (by linarith) (le_trans (by omega) (Nat.le_self_pow (by positivity) γ))), a2⟩
    have hV : MvPolynomialEvalCondition_5 Y θ Set.univ R (ZModTailDistSigData Y θ 𝒢 a) := mvPolynomialCastRingHom_2 h𝒢 ⊤ fun i => ⟨a i, trivial⟩
    refine ⟨Nat.find (ex S hl.1.1), not_lt.1 fun lt => ?_, Nat.find_spec (ex S hl.1.1)⟩
    have mvPolynomialBound_2 := Nat.find_spec (ex S hl.1.1)
    have aevalEqZero : ∀ N, N < Nat.find (ex S hl.1.1) → ¬ EncArrTopEncData S N := fun N => Nat.find_min _
    generalize Nat.find (ex S hl.1.1) = x at lt mvPolynomialBound_2 aevalEqZero
    have mvPolynomialInProof_9 := solve (a := c * (k * k * k * k * 4)) (β := β) DerivationMvPowerSeriesCondition (Nat.pow_pos (n := 3 ^ i) hValuePos_30) (lt_of_le_of_lt
      (pow_le_pow_right₀ (by linarith) (by
        have m1 : γ ≤ γ ^ 3 ^ i := Nat.le_self_pow (by positivity) γ
        rw [pow_succ 3, pow_mul]
        generalize γ ^ 3 ^ i = m at m1 ⊢
        generalize c * (k * k * k * k * 4) = α at hγ ⊢
        calc _ = m * (8 * α * m + (2 * β + 2) * 1) := by ring
          _ ≤ m * (8 * α * m + (2 * β + 2) * m) := by gcongr; omega
          _ = m * m * (8 * α + 2 * β + 2) := by ring
          _ ≤ m * m * m := by gcongr; omega
          _ = _ := by ring)) lt)
    obtain ⟨f1, f2, f3Impl⟩ := mvPolynomialLePow_5 hV x
    have u0 := (ub x).1
    have logLeNatAbs : Real.log (((((((x + β) ^ c) ^ k) ^ k) ^ k) ^ k) ^ 4 : ℕ) = (c * (k * k * k * k * 4) : ℕ) * Real.log (x + β) := by
      simp only [← pow_mul]; push_cast; rw [Real.log_pow]; push_cast; ring
    generalize (x + β) ^ c = u at f2 f3Impl u0 logLeNatAbs
    have primrecGtUnpair := existsMatrixFinrank (existsMatrixFinrank u0)
    have wittVector := existsMatrixFinrank primrecGtUnpair
    have weierstrassCurve_3 := (f3Impl W (Set.mem_iUnion₂.2 ⟨S, ⟨hl.1.1, mvPolynomialBound_2⟩, hInterIdentity_2 hW hl⟩)).2
    obtain ⟨c₀, c₁, supportLeLog, b1Impl, b2Impl⟩ := sl W hW.1 hw (by omega) (hw ▸ weierstrassCurve_3)
    set 𝒞 := ⋃ T ∈ {S | subMembershipSubalgebra S ∧ EncArrTopEncData S x}, {W | affineHeightIdeal Y θ (ZModTailDistSigData Y θ 𝒢 a ∩ T) W}
    let B : Set A → Set ℂ := fun U => {t | (∀ p ∈ U, θ p c₁ = t * θ p c₀) ∧ ∃ p ∈ U, θ p c₀ ≠ 0}
    have B1Impl : ∀ U, (B U).Subsingleton := fun U t ⟨a, p, m, z⟩ t' b => mul_right_cancel₀ z ((a p m).symm.trans (b.1 p m))
    have g1 : (⋃ Y' ∈ 𝒞, {U | affineHeightIdeal Y θ (W ∩ Y') U}).Finite := f1.biUnion fun Y' m => (n2Impl _ (n1 _ _ hW.1.1 (f3Impl _ m).1.1)).1
    have g2 := ncardBound_17 f1 (fun Y' => {U | affineHeightIdeal Y θ (W ∩ Y') U}) fun Y' m => (co _ (by omega) (by omega)
      (univInProof_10 (isUnitComap W hW.1 (by omega) weierstrassCurve_3) (isUnitComap Y' (f3Impl _ m).1 (by omega) (f3Impl _ m).2))).1
    have continuousLinearMapInProof := ncardBound_17 g1 B fun U _ => (Set.ncard_le_one (B1Impl U).finite).2 fun a h b h' => B1Impl U h h'
    have v1 : ((u ^ k) ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := Nat.le_self_pow k1Impl _
    have v2 : (u ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := (Nat.le_self_pow k1Impl _).trans v1
    have v3 : u ≤ (((u ^ k) ^ k) ^ k) ^ k := ((Nat.le_self_pow k1Impl _).trans (Nat.le_self_pow k1Impl _)).trans v2
    replace f2 := f2.trans (Nat.mul_le_mul v3 v2)
    replace b1Impl := b1Impl.trans v1
    have gLePow : 2 ≤ (((u ^ k) ^ k) ^ k) ^ k := by omega
    generalize (((u ^ k) ^ k) ^ k) ^ k = v at g2 f2 b1Impl gLePow logLeNatAbs
    obtain ⟨_, ⟨t, t0, rfl⟩, tb⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := (Nat.cast : ℕ → ℂ) '' Set.Iic (v ^ 4))
      (s := supportLeLog ∪ ⋃ U ∈ ⋃ Y' ∈ 𝒞, {U | affineHeightIdeal Y θ (W ∩ Y') U}, B U) (by
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
        refine Nat.lt_succ_of_le ((Set.ncard_union_le _ _).trans ?_)
        rw [Set.ncard_coe_finset]
        calc _ ≤ v + v * v * v * 1 := add_le_add b1Impl (continuousLinearMapInProof.trans (Nat.mul_le_mul_right _ (g2.trans (Nat.mul_le_mul_right _ f2))))
          _ ≤ v * v * v + v * v * v * 1 := by gcongr; nlinarith
          _ = v * v * v * 2 := by ring
          _ ≤ v * v * v * v := by gcongr
          _ = _ := by ring) (supportLeLog.finite_toSet.union (g1.biUnion fun U _ => (B1Impl U).finite))
    obtain ⟨⟨q, q1Impl, q2Impl⟩, b3Impl⟩ := b2Impl t
    obtain ⟨W₁, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩ := b3Impl fun h => tb (.inl h)
    let 𝒢' : Set (MvPolynomial (Fin (μ + 1) ⊕ κ) ℤ) :=
      insert (X (.inr c₁) - X (.inl 0) * X (.inr c₀)) (rename (Sum.map Fin.succ id) '' 𝒢)
    have e : ∀ p, p ∈ ZModTailDistSigData Y θ 𝒢' (Fin.cons t a) ↔ p ∈ ZModTailDistSigData Y θ 𝒢 a ∧ θ p c₁ = t * θ p c₀ := fun p => by
      simp only [ZModTailDistSigData, 𝒢', Set.mem_setOf_eq, Set.forall_mem_insert, Set.forall_mem_image, aeval_rename, Sum.elim_comp_map,
        map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, sub_eq_zero]
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have p' : MatrixAttributeFromColsData R 𝒢' := by
      rintro _ (rfl | ⟨F, m, rfl⟩)
      · refine ⟨matrixInProof_46 (b := 2) (fun s ρ r1 r2 => ?_) (le_trans (by norm_num) hR), 1, ?_⟩
        · simp only [map_sub, map_mul, aeval_X]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          nlinarith [r2 (.inr c₁), mul_le_mul (r2 (.inl 0)) (r2 (.inr c₀)) (norm_nonneg _) (by linarith)]
        · exact (weightedHomogeneousSubmodule ℤ _ 1).sub_mem (isWeightedHomogeneous_X ℤ _ _)
            ((isWeightedHomogeneous_X ℤ _ _).mul (isWeightedHomogeneous_X ℤ _ _))
      · obtain ⟨h1, n, h2⟩ := h𝒢 F m
        refine ⟨fun s ρ r1 r2 => by rw [aeval_rename]; exact h1 _ ρ r1 fun i => r2 _, n, fun m' hm => ?_⟩
        obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
        rw [← h2 h₀, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
        exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
    obtain ⟨U, ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4⟩, powBoundInProof_18⟩ := factorialBound (fun U => F.Subvariety Y (F.isHomogeneousIdentity θ) U ∧ U ⊆ ZModTailDistSigData Y θ 𝒢' (Fin.cons t a) ∧ W₁ ⊆ U ∧
      F.defect Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra U ≤ F.defect Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra W₁) W₁
      ⟨w1Impl, fun p m => (e p).2 ⟨hW.2.1 (submoduleExpSym p m).1, (submoduleExpSym p m).2⟩, subset_rfl, le_rfl⟩ fun _ h => h.1
    obtain ⟨T, hT⟩ := topIdentity_2 U oneMemPow
    obtain ⟨N, a1, a2⟩ := ih (μ + 1) (by omega) 𝒢' p' _ d _ (NumberFieldFinrankCondition_4.logGtRec ha t) (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_mono (Set.image_mono fun p m => ((e p).1 m).1)) fun z => q2Impl (by
        have := (Submodule.span_le (p := LinearMap.ker ((LinearMap.proj c₁ : (κ → ℂ) →ₗ[ℂ] ℂ) - (t : ℂ) • LinearMap.proj c₀))).2
          (by rintro _ ⟨p, m, rfl⟩; simpa [sub_eq_zero] using ((e p).1 m).2) (z (Submodule.subset_span ⟨q, hW.2.1 q1Impl, rfl⟩))
        simpa [sub_eq_zero] using this))) (Nat.le_of_lt_succ hi)) U T
      ⟨oneMemPow, powBoundInProof, fun U' a b c => not_le.1 fun z => powBoundInProof_18 U' ⟨a, c, oneBound.trans b.1, z.trans mulBoundInProof_4⟩ b⟩ hT
    have rangeIoiDivisorsImage_2 : N < x := by
      have analyticAtInProof := Real.log_natCast_nonneg t
      have l1 : Real.log t ≤ Real.log (v ^ 4 : ℕ) := by
        rcases t.eq_zero_or_pos with rfl | z
        · simpa using Real.log_natCast_nonneg v
        · exact Real.log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 t0)
      exact_mod_cast (a1.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)).trans_lt mvPolynomialInProof_9
    obtain ⟨Y', ⟨y1Impl, y2⟩, hRLeY⟩ := factorialBound (fun Y' => (F.Subvariety Y (F.isHomogeneousIdentity θ) Y' ∧ Y' ⊆ ZModTailDistSigData Y θ 𝒢 a ∩ T) ∧ U ⊆ Y') U
      ⟨⟨oneMemPow, fun p m => ⟨((e p).1 (powBoundInProof m)).1, hT.1.2 m⟩⟩, subset_rfl⟩ fun _ h => h.1.1
    have ofApplyExtIffEq_2 : Y' ∈ 𝒞 := Set.mem_iUnion₂.2 ⟨T, ⟨hT.1.1, mono T N x rangeIoiDivisorsImage_2.le a2⟩, y1Impl, fun Z a b =>
      by_contra fun z => hRLeY Z ⟨a, y2.trans b⟩ ⟨b, z⟩⟩
    have hInrIdentity_12 : W ⊆ Y' := by_contra fun z => tb (.inr (Set.mem_iUnion₂.2 ⟨W₁, Set.mem_iUnion₂.2 ⟨Y', ofApplyExtIffEq_2,
      ⟨w1Impl, fun p m => ⟨(submoduleExpSym p m).1, y2 (oneBound m)⟩⟩, fun Z a b => by_contra fun z' => by
        have k1Impl := (addLePow _ w1Impl).2 _ a.1 ⟨b, z'⟩
        have k2Impl := (addLePow _ a.1).2 _ hW.1 ⟨fun _ m => (a.2 m).1, fun s => z fun _ m => (a.2 (s m)).2⟩
        omega⟩, fun p m => (submoduleExpSym p m).2, submoduleInProof_20⟩))
    have d1 := (addLePow _ oneMemPow).2 _ y1Impl.1 ⟨y2, fun z => q2Impl ((e q).1 (powBoundInProof (z (hInrIdentity_12 q1Impl)))).2⟩
    have d2 := isoPhiReplace w1Impl hl.1.1 fun p m => hl.1.2 (submoduleExpSym p m).1
    have d3 := isoPhiReplace y1Impl.1 hT.1.1 fun p m => (y1Impl.2 m).2
    rw [differentiableOnGtEval_2 hT] at mulBoundInProof_4
    have mulLePow : Y' ⊆ W := by_contra fun z => by
      have := hW.2.2 Y' y1Impl.1 ⟨hInrIdentity_12, z⟩ fun p m => (y1Impl.2 m).1
      rw [differentiableOnGtEval_2 hl] at this; omega
    have valuationIdentity_8 := powBoundInProof_3 _ _ mulLePow
    have ST : S ⊆ T := hl.2 ⟨hT.1.1, fun p m => (y1Impl.2 (hInrIdentity_12 m)).2⟩
    refine aevalEqZero N rangeIoiDivisorsImage_2 ((ST.antisymm (by_contra fun z => ?_)).symm ▸ a2)
    have := (addLePow _ (hS.sub S hl.1.1).1).2 _ (hS.sub T hT.1.1).1 ⟨ST, z⟩
    omega
  intro μ hμ 𝒢 h𝒢 a d H ha
  have DerivationMvPowerSeriesCondition := NumberFieldFinrankCondition_4.aIdentity ha
  have aevalEqZero := main (R + 1) μ (integralBoundEqMin hR (Le.add (.subInProof_2 hμ) (Le.add (.subInProof_2 le_rfl) .ackBound))) 𝒢 h𝒢 a d H ha
    (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simpa using hn)))
  have boundedDegreeRename_2 : Le 20 c (γ ^ 3 ^ (R + 1)) := by
    rw [hγ]
    repeat' first | exact Le.subInProof_2 hc | exact Le.subInProof_2 le_rfl | exact Le.mono bkImpl (by decide) | exact Le.mono hMatrixGtIdentity_2 (by decide) | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul | apply Le.pow
  generalize γ ^ 3 ^ (R + 1) = m at aevalEqZero boundedDegreeRename_2
  have fl := Nat.floor_le (pow_nonneg (show (0 : ℝ) ≤ d + H + 2 by linarith) m)
  have ofRealIdentity : ∀ W S, _ → _ → EncArrTopEncData S ⌊(d + H + 2 : ℝ) ^ m⌋₊ := fun W S a b =>
    let ⟨N, h1, h2⟩ := aevalEqZero W S a b; mono S N _ (Nat.le_floor h1) h2
  generalize ⌊(d + H + 2 : ℝ) ^ m⌋₊ = N at fl ofRealIdentity
  obtain ⟨f1, f2, f3Impl⟩ := mvPolynomialLePow_5 (mvPolynomialCastRingHom_2 h𝒢 ⊤ fun i => ⟨a i, trivial⟩ : MvPolynomialEvalCondition_5 Y θ Set.univ R (ZModTailDistSigData Y θ 𝒢 a)) N
  have constantCoeffEqAdd := fun W (h : W ∈ {W | F.Optimal Y (F.isHomogeneousIdentity θ) subMembershipSubalgebra (ZModTailDistSigData Y θ 𝒢 a) W}) => (topIdentity_2 W h.1).elim fun S l =>
    (Set.mem_iUnion₂.2 ⟨S, ⟨l.1.1, ofRealIdentity W S h l⟩, hInterIdentity_2 h l⟩ : W ∈ ⋃ T ∈ {S | subMembershipSubalgebra S ∧ EncArrTopEncData S N}, {W | affineHeightIdeal Y θ (ZModTailDistSigData Y θ 𝒢 a ∩ T) W})
  have u0 : 0 < (N + β) ^ c := Nat.pow_pos (by omega)
  refine ⟨_, ?_, f1.subset constantCoeffEqAdd, (Set.ncard_le_ncard constantCoeffEqAdd f1).trans f2, fun W h => ⟨MvPolynomialUnivCondition.mono (f3Impl W (constantCoeffEqAdd W h)).2
    (Nat.le_mul_of_pos_left _ u0), (topIdentity_2 W h.1).imp fun S l => ⟨l, mono S N _ (((Nat.le_add_right _ β).trans
      (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))) (ofRealIdentity W S h l)⟩⟩⟩
  have h1 : (β : ℝ) + 1 ≤ (d + H + 2) ^ β := le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two DerivationMvPowerSeriesCondition _)
  have h2 : (1 : ℝ) ≤ (d + H + 2) ^ m := one_le_pow₀ (by linarith)
  have h3 : (N : ℝ) + β ≤ (d + H + 2) ^ (m + β) := by rw [pow_add]; nlinarith [Nat.cast_nonneg (α := ℝ) β]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (up (integralBoundEqMin c0 (Le.mul (Le.add boundedDegreeRename_2.mono hMatrixGtIdentity_2.mono)
    (Le.add (.subInProof_2 le_rfl) (Le.mul (.subInProof_2 le_rfl) (Le.mul bkImpl.mono bkImpl.mono))))))

end MixedSiegelBounds.A
