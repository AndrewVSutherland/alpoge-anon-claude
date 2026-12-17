import P.InvariantKernelsAndNorms.FundamentalDomains.MaximalIdealIdentity
import P.InvariantKernelsAndNorms.FundamentalDomains.ProveClosedDistanceConstraints
import P.InvariantKernelsAndNorms.FundamentalDomains.CompletionIdentity
import P.SpecialClosureComplexity.AdicRootDecompositions.Submonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition RealInnerProductSpace IsUltrametricDist
open W (subgroupInProof_4 matrixInProof_6)
variable {D : Dt} {r : ℕ} [hr : Fact r.Prime]

structure SubmoduleMatrixCondition {G : Type} [Group G] [TopologicalSpace G] (x : Fin 3 → Fin 3 → ℚ_[r] → G) : Prop where
  addBound_2 : ∀ i j, i ≠ j → Continuous (x i j) ∧ x i j 0 = 1 ∧ ∀ a b, x i j (a + b) = x i j a * x i j b
  mvPolynomialNeAeval : ∀ i j k, i ≠ j ∧ k ≠ i ∧ k ≠ j → ∀ a b, x i j a * x j k b = x j k b * x i j a * x i k (a * b) ∧
    Commute (x i k a) (x i j b) ∧ Commute (x i k a) (x j k b)
theorem xIdentity_41 {Z} (T : SpanBoundArithmeticActionCondition D Z) (G : Subgroup (GL (Fin D.n) ℚ_[r])) (m : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, mulEqOneCommIsNilpotent n t ∈ G) :
    ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, SubmoduleMatrixCondition x ∧ ∀ i j (d : i ≠ j) t, (x i j t).1 = mulEqOneCommIsNilpotent (T.aevalEqZero_2 d) t := by
  obtain ⟨x, h⟩ : ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, ∀ i j (d : i ≠ j) t, x i j t = ⟨mulEqOneCommIsNilpotent (T.aevalEqZero_2 d) t, m _ _ t⟩ :=
    ⟨fun i j t => if d : i ≠ j then ⟨mulEqOneCommIsNilpotent (T.aevalEqZero_2 d) t, m _ _ t⟩ else 1, fun i j d t => dif_pos d⟩
  have c0 : ∀ {A B : MatrixMvPolynomialCondition D.n ℚ_[r]}, ad D.L _ A *ᵥ B = 0 → ∀ a b : ℚ_[r], Commute (ad D.L _ (a • A)) (ad D.L _ (b • B)) := fun e a b =>
    sub_eq_zero.1 (by rw [← mulIdentity_3, matrixMapSmulEq a, smul_mulVec, mulVec_smul, e, smul_zero, smul_zero, valueEqZero])
  have c1 : ∀ {i j k l} (d : i ≠ j) (d' : k ≠ l), ad D.L _ (Z i j) *ᵥ Z k l = 0 → ∀ a b, Commute (x i j a) (x k l b) := fun d d' e a b => by
    rw [h _ _ d, h _ _ d']
    exact Subtype.ext (Units.ext (heightConjectureIffRoot (heightConjectureIffRoot (c0 e a b).symm.eq (isNilpotentInProof_2 (T.aevalEqZero_2 d) a) (isNilpotentInProof_2 (T.aevalEqZero_2 d) a)).symm
      (isNilpotentInProof_2 (T.aevalEqZero_2 d') b) (isNilpotentInProof_2 (T.aevalEqZero_2 d') b)))
  refine ⟨x, ⟨fun i j d => ?_, fun i j k ⟨d, p, q⟩ a b => ?_⟩, fun i j d t => by rw [h i j d]⟩
  · rw [funext (h i j d)]
    exact ⟨(continuousEqOne (T.aevalEqZero_2 d)).1.subtype_mk _, Subtype.ext (continuousEqOne (T.aevalEqZero_2 d)).2, fun a b => Subtype.ext (Units.ext (show totalDegreeGt D _ = totalDegreeGt D _ * totalDegreeGt D _ by
      rw [totalDegreeGt, add_smul, addIdentity_2]
      exact IsNilpotent.exp_add_of_commute (c0 (valueEqZero_5 _) a b) (isNilpotentInProof_2 (T.aevalEqZero_2 d) a) (isNilpotentInProof_2 (T.aevalEqZero_2 d) b)))⟩
  obtain ⟨-, e1, e2⟩ := (T.rel i k p.symm).2 j d.symm q.symm
  refine ⟨?_, c1 p.symm d e1 a b, c1 p.symm q.symm e2 a b⟩
  rw [h _ _ d, h _ _ q.symm, h _ _ p.symm]
  exact Subtype.ext (Units.ext (expIdentity_32 (isNilpotentInProof_2 (T.aevalEqZero_2 d) a) (isNilpotentInProof_2 (T.aevalEqZero_2 q.symm) b) (by
    rw [← mulIdentity_3, matrixMapSmulEq a, smul_mulVec, mulVec_smul, smul_smul, show ad D.L _ (Z i j) *ᵥ Z j k = _ from ((T.rel i j d).2 k p q).1])
    (c0 e1 _ a) (c0 e2 _ b)))
section
variable {G : Type} [Group G] [TopologicalSpace G] {x : Fin 3 → Fin 3 → ℚ_[r] → G} (h : SubmoduleMatrixCondition x)
include h
theorem SubmoduleMatrixCondition.fderivIdentity {i j} (d : i ≠ j) (a) : (x i j a)⁻¹ = x i j (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [← (h.addBound_2 i j d).2.2, add_neg_cancel, (h.addBound_2 i j d).2.1])
theorem SubmoduleMatrixCondition.mvPolynomialIffHyperfilter {i j} (d : i ≠ j) (a) : Tendsto (fun m : ℕ => x i j a ^ r ^ m) atTop (𝓝 1) := by
  have : ∀ N : ℕ, x i j (N * a) = x i j a ^ N := fun N => by
    induction N with
    | zero => simp [(h.addBound_2 i j d).2.1]
    | succ N ih => rw [Nat.cast_succ, add_one_mul, (h.addBound_2 i j d).2.2, ih, pow_succ]
  simp only [← this, Nat.cast_pow, ← (h.addBound_2 i j d).2.1]
  exact ((h.addBound_2 i j d).1.tendsto 0).comp (zero_mul a ▸ tendstoGtAtTop_10.mul_const a)
theorem SubmoduleMatrixCondition.existsNumberFieldFinrank {g k : G} (a : g ∈ Subgroup.zpowers (x 2 0 (r : ℚ_[r])⁻¹)) (b : k ∈ Subgroup.closure {x 0 1 1, x 1 2 1}) :
    (∃ t, ‖t‖ ≤ r ∧ g = x 2 0 t) ∧ ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ k = x 0 1 a * x 1 2 b * x 0 2 c := by
  have u : ∀ {a b : ℚ_[r]} {c : ℝ}, ‖a‖ ≤ c → ‖b‖ ≤ c → ‖a + b‖ ≤ c := fun a b => (norm_add_le_max _ _).trans (max_le a b)
  have ad := fun i j d => (h.addBound_2 i j d).2.2
  refine ⟨(Subgroup.zpowers_le (H := ⟨⟨⟨{g | ∃ t : ℚ_[r], ‖t‖ ≤ r ∧ g = x 2 0 t}, fun ⟨s, a, e⟩ ⟨t, b, f⟩ =>
    ⟨s + t, u a b, by rw [e, f, ad 2 0 (by decide)]⟩⟩, 0, by simp, (h.addBound_2 2 0 (by decide)).2.1.symm⟩, fun ⟨s, a, e⟩ =>
      ⟨-s, by rwa [norm_neg], by rw [e, h.fderivIdentity (by decide)]⟩⟩)).2 ⟨_, by simp, rfl⟩ a, ?_⟩
  have st : ∀ s : ℚ_[r], ‖s‖ ≤ 1 → ∀ g, g = x 0 1 s ∨ g = x 1 2 s → ∀ k, (∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧
      k = x 0 1 a * x 1 2 b * x 0 2 c) → ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ g * k = x 0 1 a * x 1 2 b * x 0 2 c := by
    rintro s n _ (rfl | rfl) _ ⟨a, b, c, ⟨p, q, w⟩, rfl⟩
    · exact ⟨s + a, b, c, ⟨u n p, q, w⟩, by simp only [ad 0 1 (by decide), mul_assoc]⟩
    refine ⟨a, s + b, -(a * s) + c, ⟨p, u n q, u (by rw [norm_neg, norm_mul]; exact mul_le_one₀ p (norm_nonneg _) n) w⟩, ?_⟩
    rw [ad 1 2 (by decide), ad 0 2 (by decide), ← h.fderivIdentity (by decide), ← mul_assoc (x 0 1 a), (h.mvPolynomialNeAeval 0 1 2 (by decide) a s).1,
      mul_assoc _ (x 0 2 _), (h.mvPolynomialNeAeval 0 1 2 (by decide) _ b).2.2.eq]
    group
  induction b using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, 0, by simp, by simp [h.addBound_2]⟩
  | mul_left g m k _ ih => exact st 1 (by simp) g m k ih
  | inv_mul_cancel g m k _ ih =>
    exact st (-1) (by simp) _ (m.imp (fun e => e ▸ h.fderivIdentity (by decide) 1) fun e : g = _ => e ▸ h.fderivIdentity (by decide) 1) k ih
end

theorem normLeBoundedContinuousFunction (tau : PrimeCoprimeCondition_2) (denseInProof_3 : SubmoduleMeasureCondition) (derivationCondition_2 : DerivationCondition) (sp : W.IsStarProjectionCondition D) (mulLeAck_2 : 16 ≤ r) {Z} (T : SpanBoundArithmeticActionCondition D Z) {ν : FlipCondition D.n ℚ_[r] → ℝ → Prop} {c : ℝ}
    (n1 : ν 1 1) (n2Impl : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) (toNNRealSubmodule : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (totalDegreeGt D (t • Z i j)) c)
    {Δ : Type} [Group Δ] (a : Δ →* FlipCondition D.n ℚ) (ha : ∀ α, α ∈ subfieldInProof_2 D r 3 ↔ ∃ δ, a δ = α) (R : InlCondition Δ)
    (smImpl : Dense {v | ∃ j, R.submoduleMatrix_2 {δ | ∃ γ ∈ D.subMembership (3 * r ^ j), isAlgebraicIff γ = a δ} v}) {u v e : R.H} (e1 : R.submoduleMatrix_2 Set.univ e) (e2 : ‖e‖ = 1)
    (eg : ∀ w j, R.submoduleMatrix_2 {δ | ∃ γ ∈ D.subMembership (3 * r ^ j), isAlgebraicIff γ = a δ} w → subgroupInProof_4 D ⊆ closure (matrixInProof_6 '' (a '' {δ | R.π δ w = w})) → ⟪w, u⟫ = ⟪w, v⟫)
    {j : ℕ} (lt : ‖u‖ * ‖v‖ < 2 ^ j * ⟪u, e⟫ ^ 2) : ∃ δ g, ⟪R.π δ u, v⟫ ≠ 0 ∧ ν g ((c ^ 4) ^ (j + 1)) ∧ ‖canonicalHeights_3 (a δ) - g‖ < 1 := by
  have addBound : 3 < r := by omega
  obtain ⟨p, hp⟩ : ∃ p : Δ →* GL (Fin D.n) ℚ_[r], ∀ δ, (p δ).1 = canonicalHeights_3 (a δ) := ⟨((idealEqFinrank ℚ_[r]).toMonoidHom.comp a).toHomUnits, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Subgroup (GL (Fin D.n) ℚ_[r]), (G : Set _) = closure (Set.range p) := ⟨p.range.topologicalClosure, rfl⟩
  have cG : IsClosed (G : Set (GL (Fin D.n) ℚ_[r])) := hG ▸ isClosed_closure
  have aevalInProof_93 : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, mulEqOneCommIsNilpotent n t ∈ G := fun Y n t => hG.ge
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (Metric.mem_closure_iff.2 fun ε e => by
      obtain ⟨α, m, d⟩ := derivationCondition_2 D r 3 _ (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.notBallCountable sp) three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 addBound.ne) (isNilpotentInProof_2 n t) ε e
      obtain ⟨δ, rfl⟩ := (ha α).1 m
      exact ⟨_, ⟨_, ⟨δ, rfl⟩, hp δ⟩, by rw [dist_comm, dist_eq_norm]; exact (normIff_3 e).2 d⟩))
  obtain ⟨q, hq⟩ : ∃ q : Δ →* G, ∀ δ, (q δ).1 = p δ := ⟨p.codRestrict G fun δ => hG.ge (subset_closure ⟨δ, rfl⟩), fun _ => rfl⟩
  have dq : DenseRange q := Subtype.dense_iff.2 (hG.le.trans (closure_mono (by rintro _ ⟨δ, rfl⟩; exact ⟨_, ⟨δ, rfl⟩, hq δ⟩)))
  have comapIffValuation : Continuous fun g : G => g.1.1 := Units.continuous_val.comp continuous_subtype_val
  replace smImpl : Dense {v | ∃ O, IsOpen O ∧ 1 ∈ O ∧ R.submoduleMatrix_2 (q ⁻¹' O) v} := smImpl.mono fun w h => h.elim fun j f =>
    ⟨_, isOpen_lt (comapIffValuation.sub continuous_const).norm continuous_const, show ‖(1 : FlipCondition D.n ℚ_[r]) - 1‖ < ‖(r : ℚ_[r])‖ ^ j by
      rw [sub_self, norm_zero]; exact pow_pos tendstoGtAtTop j, fun δ m => f δ (subMembershipPos addBound ((ha _).2 ⟨δ, rfl⟩) (by rw [← hp, ← hq]; exact m))⟩
  obtain ⟨π, p1, p2⟩ := extendIsometricRepOfDenseRange Δ G q R dq (smImpl.mono fun w h => h.imp fun O o => ⟨o.1.mem_nhds o.2.1, o.2.2⟩)
  obtain ⟨x, hx, ex⟩ := xIdentity_41 T G aevalInProof_93
  obtain ⟨y, hy⟩ : ∃ y, y = ![x 0 1 1, x 1 2 1, x 2 0 (r : ℚ_[r])⁻¹] := ⟨_, rfl⟩
  obtain ⟨u₀, pairIdentity, starIdentitySubEqAddNeg⟩ : ∃ u₀, (∀ i, π (y i) u₀ = u₀) ∧ ∀ w, (∀ i, π (y i) w = w) → ⟪w, u - u₀⟫ = 0 := by
    obtain ⟨P, hP⟩ := W.split ⟨⟨⟨{w | ∀ i, π (y i) w = w}, fun a b i => by rw [map_add, a i, b i]⟩, fun i => map_zero _⟩,
      fun c w a i => by rw [map_smul, a i]⟩ (show IsClosed {w | ∀ i, π (y i) w = w} from
        Set.setOf_forall _ ▸ isClosed_iInter fun i => isClosed_eq (π (y i)).continuous continuous_id)
    exact ⟨P u, hP u⟩
  obtain ⟨S, hS⟩ : ∃ S : Subgroup G, ∀ g, g ∈ S ↔ π g u₀ = u₀ :=
    ⟨⟨⟨⟨{g | π g u₀ = u₀}, fun {g _} a b => by rw [Set.mem_setOf_eq, map_mul]; exact (congrArg (π g) b).trans a⟩, by simp⟩,
      fun {g} a => by rw [Set.mem_setOf_eq, map_inv]; exact (π g).symm_apply_eq.2 (Eq.symm a)⟩, fun _ => Iff.rfl⟩
  have cS : IsClosed (S : Set G) := Set.ext hS ▸ isClosed_eq (p2 u₀).1 continuous_const
  have idealMvPowerSeries_4 : ∀ δ, (∃ g ∈ S.map G.subtype, g.1 = canonicalHeights_3 (a δ)) → R.π δ u₀ = u₀ := by
    rintro δ ⟨_, ⟨g, m, rfl⟩, e⟩
    rw [← p1, show q δ = g from Subtype.ext (Units.ext (by rw [hq, hp]; exact e.symm))]
    exact (hS g).1 m
  have mvPolynomialInlIdentityMem : ∀ i j t, i ≠ j → x i j t ∈ S := (gen G r).1 x S cS (fun i j d => ⟨(hx.addBound_2 i j d).1, fun a b => ⟨(hx.addBound_2 i j d).2.2 a b,
    fun k p q => by
      have c := hx.mvPolynomialNeAeval i j k ⟨d, p, q⟩
      rw [(c a b).1, ← ((c _ b).2.2.mul_right (c _ a).2.1).eq]; group⟩⟩)
    ((hS _).2 (by subst hy; exact pairIdentity 0)) ((hS _).2 (by subst hy; exact pairIdentity 1)) ((hS _).2 (by subst hy; exact pairIdentity 2))
  obtain ⟨⟨i, g1⟩, g2⟩ := subMembershipSubsetClosure tau denseInProof_3 D r (S.map G.subtype) sp addBound T (cG.isClosedEmbedding_subtypeVal.isClosedMap _ cS)
    (fun i j d t => ⟨_, mvPolynomialInlIdentityMem i j t d, ex i j d t⟩) (by
      rintro _ ⟨s, m, rfl⟩ Y n t
      exact ⟨⟨_, aevalInProof_93 Y n 1⟩, (hS _).2 ((gen G r).2 ⟨R.H, π⟩ u₀ s _ (p2 u₀).1 ((hS s).1 m) (tendsto_subtype_rng.2 t)), rfl⟩)
  have k1Impl : ⟪u₀, u⟫ = ⟪u₀, v⟫ := eg u₀ i (fun δ h => h.elim fun γ m => idealMvPowerSeries_4 δ (m.2 ▸ g1 γ m.1)) (g2.trans (closure_mono (Set.image_mono
    fun α m => ((ha α).1 m.1).elim fun δ e => ⟨δ, idealMvPowerSeries_4 δ (by rw [e]; exact m.2), e⟩)))
  have k2Impl : ⟪u, e⟫ ^ 2 ≤ |⟪u₀, v⟫| := by
    have a := starIdentitySubEqAddNeg u₀ pairIdentity
    have b := starIdentitySubEqAddNeg e fun i => (p2 e).2 _ isOpen_univ e1 _ trivial
    rw [inner_sub_right, sub_eq_zero] at a b
    rw [← k1Impl, a, real_inner_comm, b, real_inner_self_eq_norm_sq, abs_pow]
    exact sq_le_sq.2 (by simpa [e2] using abs_real_inner_le_norm e u₀)
  have totalDegreeEqElim : ∀ i j t, i ≠ j → Dense {w | ∃ m, π (x i j t ^ r ^ m) w = w} := fun i j t d => smImpl.mono fun w h => h.elim fun O o =>
    ((hx.mvPolynomialIffHyperfilter d t).eventually (o.1.mem_nhds o.2.1)).exists.imp fun _ => (p2 w).2 O o.1 o.2.2 _
  have k3 := fun i j k d a b => And.intro (hx.mvPolynomialNeAeval i j k d a b).1 (And.intro (hx.mvPolynomialNeAeval i j k d (a * b) a).2.1
    (And.intro (hx.mvPolynomialNeAeval i j k d (a * b) b).2.2 (totalDegreeEqElim i k (a * b) d.2.1.symm)))
  obtain ⟨s, s1, s2, s3Impl⟩ := completionIdentity G ⟨R.H, π⟩ y ![x 0 2 (1 * 1), x 1 0 (1 * (r : ℚ_[r])⁻¹), x 2 1 ((r : ℚ_[r])⁻¹ * 1)] r j u v u₀ hr.1 mulLeAck_2
    (fun i => by
      subst hy
      fin_cases i
      exacts [k3 0 1 2 (by decide) _ _, k3 1 2 0 (by decide) _ _, k3 2 0 1 (by decide) _ _])
    (Set.forall_mem_range.2 pairIdentity) (fun w f => (real_inner_comm _ _).trans (starIdentitySubEqAddNeg w (Set.forall_mem_range.1 f)))
    (lt.trans_le (mul_le_mul_of_nonneg_left k2Impl (by positivity)))
  have sz : ν (s.map fun p : G × G => p.1 * p.2).prod.1.1 ((c ^ 4) ^ s.length) := by
    clear s1 s3Impl
    subst hy
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.1.pos
    have powBoundInProof_3 : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (x i j t).1.1 c := fun i j d t m => by rw [ex i j d]; exact toNNRealSubmodule i j d t m
    induction s with
    | nil => exact n1
    | cons b s ih =>
      obtain ⟨⟨m1, prodEqMul⟩, maxLeMaxRightMap⟩ := List.forall_mem_cons.1 s2
      obtain ⟨⟨t, a1, a2⟩, a, b', c', ⟨b1Impl, b2Impl, b3Impl⟩, b4Impl⟩ := hx.existsNumberFieldFinrank m1 prodEqMul
      rw [List.map_cons, List.prod_cons, List.length_cons, a2, b4Impl, show (c ^ 4) ^ (s.length + 1) = c * (c * c * c) * (c ^ 4) ^ s.length by ring]
      exact n2Impl _ _ _ _ (n2Impl _ _ _ _ (powBoundInProof_3 2 0 (by decide) t a1) (n2Impl _ _ _ _ (n2Impl _ _ _ _ (powBoundInProof_3 0 1 (by decide) a (b1Impl.trans r1))
        (powBoundInProof_3 1 2 (by decide) b' (b2Impl.trans r1))) (powBoundInProof_3 0 2 (by decide) c' (b3Impl.trans r1)))) (ih maxLeMaxRightMap)
  generalize (s.map fun p : G × G => p.1 * p.2).prod = w at s3Impl sz
  obtain ⟨δ, d1, d2⟩ := dq.exists_mem_open ((isOpen_ne_fun ((p2 u).1.inner (continuous_const (y := v))) (continuous_const (y := 0))).inter
    (isOpen_lt (comapIffValuation.sub (continuous_const (y := w.1.1))).norm (continuous_const (y := 1)))) ⟨w, s3Impl, by simp⟩
  exact ⟨δ, _, p1 δ ▸ d1, s1 ▸ sz, by rw [← hp, ← hq]; exact d2⟩

end PureShimura.InvariantKernel.M
