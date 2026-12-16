import P.SiegelThetaBounds.ThetaMapImages.ConnectedComponentInContinuousAtSnd
import P.SiegelThetaBounds.ThetaMapImages.NatCastMemPowMem
import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.I
open Filter Topology Matrix MvPolynomial
open SiegelModularVarieties.SequenceOfBlowupsCondition SiegelModularVarieties.IntegralClosureBounds
variable {g M : ℕ}

def subgroupInProof_6 (g M : ℕ) : Subgroup (submoduleAddSubmonoid g) := adjoinLeSubmodule g M ⊓ (((Int.castRingHom (ZMod 4)).mapMatrix :
  matrixSymplecticGroup g ℤ →+* matrixSymplecticGroup g (ZMod 4)).toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem subgroupIffCoreCondition {γ : submoduleAddSubmonoid g} : γ ∈ subgroupInProof_6 g M ↔ γ ∈ adjoinLeSubmodule g M ∧ CoreCondition 4 γ.1 1 := and_congr_right' (by
  change (Int.castRingHom (ZMod 4)).mapMatrix γ.1 = 1 ↔ _
  rw [← map_one (Int.castRingHom (ZMod 4)).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ 4)

theorem submoduleIdentity_183 (l2Impl : TendstoFilterCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) {𝒯} (lv : MatrixZModCondition g M 𝒯) {c₀ : toLexInProof g M} {T v v'} (h : v ∈ submoduleInProof M c₀ T)
    (h' : v' ∈ submoduleInProof M c₀ T) (e : elimSpanBound M c₀ T v = elimSpanBound M c₀ T v') : ∃ γ ∈ subgroupInProof_6 g M, v' = submoduleInProof_13 γ v := by
  have st := (a2 g M 𝒯 lv).1
  obtain ⟨-, h4, _, _, _, -, -, -, -, -, b⟩ := lv
  obtain ⟨γ, hγ, e⟩ := b.sep _ h.1 _ h'.1 ⟨_, div_ne_zero h'.2.1 h.2.1, funext fun c => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← div_eq_iff h'.2.1]
    exact (congrFun e (some c)).symm⟩
  have d : ((4 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h4.mul_left 2)
  have k : ∀ τ ∈ pNeEval g, arithmeticActionImpl (-γ.1) τ = arithmeticActionImpl γ.1 τ := fun τ hτ => by
    obtain ⟨a, b, c, d⟩ := l2Impl g
    rw [a, a, show derivationInProof (-γ.1) = -1 * derivationInProof γ.1 by ext; simp [derivationInProof], ((d _ (b γ).1).2 τ hτ).2.2 _
      (SymplecticGroup.neg_mem (one_mem _)), (c _).2]
  replace e := (((j2Impl g).2.1 v').1.symm.trans (congrArg isTranscendenceBasisEqTrdeg e))
  obtain c | c := b.idealIdentity_2 γ hγ
  · exact ⟨γ, subgroupIffCoreCondition.2 ⟨hγ, fun i j => d.trans (c i j)⟩, e⟩
  · refine ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, subgroupIffCoreCondition.2 ⟨(st _).2 fun τ hτ => (k τ hτ).symm ▸
      (st γ).1 hγ τ hτ, fun i j => ?_⟩, e.trans (congrArg isTranscendenceBasisEqTrdeg (k _ h.1).symm)⟩
    have := (d.trans (c i j)).neg_right
    rwa [← Matrix.neg_apply, sub_neg_eq_add, neg_add'] at this

theorem submoduleEqElim_8 (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) {c₀ : toLexInProof g M} {T : Finset (toLexInProof g M)} (hT : T.card = 4 ^ g) {τ} (h : τ ∈ pNeEval g)
    (h0 : spanBound M τ c₀ ≠ 0) {x} (e : matrixIdentity_3 M c₀ τ = x) (hx : ∀ c ∈ T, x c ≠ 0) :
    isTranscendenceBasisEqTrdeg τ ∈ submoduleInProof M c₀ T ∧ elimSpanBound M c₀ T (isTranscendenceBasisEqTrdeg τ) = fun o => o.elim (∏ c ∈ T, x c)⁻¹ x := by
  have s := (j2Impl g).1 τ h
  subst e
  refine ⟨⟨show sym (isTranscendenceBasisEqTrdeg τ) ∈ pNeEval g from s.symm ▸ h, s.symm ▸ h0, s.symm ▸ Finset.prod_ne_zero_iff.2 fun c hc =>
    (div_ne_zero_iff.1 (hx c hc)).1⟩, funext fun o => ?_⟩
  simp only [elimSpanBound, s, matrixIdentity_3, aevalIdentity_3, Finset.prod_div_distrib, Finset.prod_const, hT, inv_div]

theorem atTopSubmodule {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ Y : ℕ in atTop, submoduleInProof_10 f Y (2 ^ Y) := by
  obtain ⟨D, B, h⟩ : ∃ D B, submoduleInProof_10 f D B := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, submoduleInProof_10.C a⟩
    | add p q hp hq =>
      obtain ⟨D, B, h⟩ := hp
      obtain ⟨D', B', h'⟩ := hq
      exact ⟨_, _, (h.mono (le_max_left D D') le_rfl).add (h'.mono (le_max_right D D') le_rfl)⟩
    | mul_X p i hp => obtain ⟨D, B, h⟩ := hp; exact ⟨_, _, h.mul (submoduleInProof_10.X i)⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_ge_atTop B] with Y h1 h2 using h.mono h1 h2

theorem submoduleRename {σ τ : Type} {f : MvPolynomial σ ℤ} {D B} (h : submoduleInProof_10 f D B) (k : σ → τ) :
    submoduleInProof_10 (rename k f) D B := fun t ρ h1 h2 => aeval_rename k t f ▸ h _ ρ h1 fun i => h2 _

theorem size (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D Y : ℕ} (h : submoduleInProof_10 f D (2 ^ D))
    (hY : (Fintype.card σ + 1) * D ≤ Y) : CardNatAbsCondition Y f := by
  classical
  obtain ⟨a, b⟩ := p1 σ f D _ h
  refine ⟨Nat.cast_le.2 (a.trans (le_trans (by nlinarith) hY)),
    (Finset.sum_le_card_nsmul _ _ _ fun μ _ => b μ).trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 hY)))⟩
  have := Finset.card_le_card_of_injOn (s := f.support) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
    (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range_succ_iff.2 ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree f i).trans a)))
    DFunLike.coe_injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this
  rw [nsmul_eq_mul, Nat.cast_mul, Real.exp_nat_mul, pow_succ]
  refine mul_le_mul ((Nat.cast_le.2 this).trans ?_) ?_ (by positivity) (by positivity)
  · push_cast
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two (R := ℝ) ▸ Real.add_one_le_exp 1) _

section
variable {L : Type} [Field L] [CharZero L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L} {ev : subringInProof_12 T →+* ℂ}

def MvPolynomialAevalCondition (T : Fin (n + 1) → L) (ξ : Fin m → L) : Set ((Option (Fin n) → ℂ) × (Fin m → ℂ)) :=
  {x | ∃ φ : subringInProof_12 T →+* ℂ, x.1 = padicIntDistinct (fun i => val φ (T i)) ∧ ∀ i, x.2 i = val φ (ξ i)}

theorem isClosedInProof_9 (matrixInProof_30 : IntegralClosureBounds.PtsMatrixCondition) (h : ModelInProof S X Z T ξ ev N) : IsClosed (MvPolynomialAevalCondition T ξ) := by
  choose G _ hG using h.poly
  have a1 := mulMemAMembershipMem h
  let j : MvPolynomial (Fin m) ℚ →+* subringInProof_12 T := (aeval ξ : _ →ₐ[ℚ] L).toRingHom.codRestrict (subringInProof_12 T) fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using subringMembership_4 T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using a1 i)
  have hvImpl : ∀ (φ : subringInProof_12 T →+* ℂ) i, φ (j (MvPolynomial.X i)) = val φ (ξ i) := fun φ i =>
    (evalIdentity_13 φ _).symm.trans (congrArg _ (aeval_X ξ i))
  have hT : ∀ (φ : subringInProof_12 T →+* ℂ) (s : Fin m → ℂ), (∀ i, s i = val φ (ξ i)) →
      (fun i => val φ (T i)) = fun i => aeval s (G i) := fun φ s h => funext fun i => by
    rw [← hG, mvPolynomialIdentity_3 φ a1, funext h]
  have addBound_2 : ∀ {R : Type} [CommRing R] [Algebra R ℂ] (f : MvPolynomial (Fin m) R),
      Continuous fun x : (Option (Fin n) → ℂ) × (Fin m → ℂ) => aeval x.2 f := fun f => by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact (continuous_eval _).comp continuous_snd
  convert (isClosed_eq continuous_fst (continuous_pi fun o => addBound_2 (G ((finSuccEquiv n).symm o)))).inter
    (isClosed_biInter fun f (_ : f ∈ {f | j f = 0}) => isClosed_eq (addBound_2 f) (continuous_const (y := 0)))
    using 1
  refine Set.ext fun x => ⟨fun ⟨φ, h1, h2⟩ => ⟨h1.trans (congrArg padicIntDistinct (hT φ _ h2)), Set.mem_iInter₂.2
    fun f hf => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (RingHom.congr_fun (ringHom_ext' (f := (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom) (g := φ.comp j)
      (Subsingleton.elim _ _) fun i => (aeval_X x.2 i).trans ((h2 i).trans (hvImpl φ i).symm)) f).trans
      ((congrArg φ hf).trans (map_zero φ))
  · obtain ⟨φ, hφ⟩ := matrixInProof_30 _ _ ℂ j (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom (fun a => by
      obtain ⟨p, p1, p2⟩ := (isIntegralIffPolynomial ((subringInProof_12 T).subtype.comp j)).2 fun O hO => aMemO_2.1 a.2 O
        (fun i => hG i ▸ aevalMemAdjoin O (fun k => by simpa [j] using hO (MvPolynomial.X k)) _)
        fun q => by simpa [j] using hO (C q)
      exact ⟨p, p1, Subtype.ext ((Polynomial.hom_eval₂ p j (subringInProof_12 T).subtype a).trans p2)⟩)
      fun f hf => by have := Set.mem_iInter₂.1 h2 f hf; exact this
    have := fun i => ((aeval_X (R := ℚ) x.2 i).symm.trans (RingHom.congr_fun hφ _).symm).trans (hvImpl φ i)
    exact ⟨φ, h1.trans (congrArg padicIntDistinct (hT φ _ this).symm), this⟩

theorem linearIndependentMemSubmodule [IsAlgClosed L] (matrixInProof_30 : IntegralClosureBounds.PtsMatrixCondition) (op : CharZeroIsAlgClosedCondition_5) (h : ModelInProof S X Z T ξ ev N) {Q : MvPolynomialTotalDegreeCondition_2 (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : subringInProof_12 T →+* ℂ) k, subInProof_4 (Q.P k) (padicIntDistinct fun i => val φ (T i)) (val φ (ξ k)) = 0) {i K} (hK : 0 < K)
    (hi : ξ i ^ K = 1) : MvPolynomialMemEvalIsPrimeData Q ({x | x.2 i = S i} ∩ MvPolynomialAevalCondition T ξ) := by
  classical
  have a1 := mulMemAMembershipMem h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (isClosedInProof_9 matrixInProof_30 h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [padicIntDistinct])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds (((Polynomial.nthRootsFinset K (1 : ℂ)).erase
          (S i)).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => (Finset.mem_erase.1 h).1 h0))))]
      with w ⟨ψ, p1, p2, p3Impl⟩
    exact ⟨_, p2, by_contra fun h => p3Impl (Finset.mem_erase.2 ⟨h, (Polynomial.mem_nthRootsFinset hK _).2 (by
      rw [← valuationEqUnder ψ (a1 i), hi, valuationEqOne])⟩), ψ, funext fun o => by simp [padicIntDistinct, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (normLePow_5 h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, padicIntDistinct] using norm_le_pi_norm w (finSuccEquiv n l)

omit [CharZero L] in
theorem nz {I : CardZModCondition g M m} {t} (h : Is I X ξ t) (a1 : ∀ i, ξ i ∈ subringInProof_12 T) : ∃ R, CardSubalgebraCondition R ∧ ∀ φ : subringInProof_12 T →+* ℂ,
    val φ (ξ I.z) ≠ 0 → ∀ j, ∀ c ∈ R, val φ (ξ (cond j I.u' I.u c)) ≠ 0 := by
  obtain ⟨R, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · have : ∀ (φ : subringInProof_12 T →+* ℂ) i (u : toLexInProof g M → Fin m), ξ i * ∏ c ∈ R, ξ (u c) = 1 →
        ∀ c ∈ R, val φ (ξ (u c)) ≠ 0 := fun φ i u e => by
      replace e := congrArg (val φ) e
      rw [algebraMapInProof_2 φ (a1 _) (prod_mem fun _ _ => a1 _), prodIdentity_4 φ _ fun _ _ => a1 _, valuationEqOne] at e
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    exact ⟨R, h.1, fun φ _ j => j.rec (this φ _ _ h.2.1) (this φ _ _ h.2.2.1)⟩
  · obtain ⟨-, h1, -, -, h2, -, h3, ⟨R, h4, h5⟩, -⟩ := h
    refine ⟨R, h4, fun φ h0 j c hc => ?_⟩
    obtain ⟨e1, e2⟩ := (h3 c (Finset.disjoint_left.1 h5 hc)).imp (congrArg (val φ)) (congrArg (val φ))
    rw [algebraMapInProof_2 φ (a1 _) (a1 _), valuationEqOne] at e2
    rw [algebraMapInProof_2 φ (pow_mem (a1 _) _) (a1 _), valuationEqUnder φ (a1 _), valuationEqUnder φ (a1 _)] at e1
    rw [show ξ (cond j I.u' I.u c) = ξ (I.u c) from j.rec rfl (h2 c)]
    exact ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ h0) (left_ne_zero_of_mul_eq_one e2))

theorem evalEqAeval_3 (t : Fin (n + 1) → ℂ) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    eval (padicIntDistinct t) (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) = aeval t (MvPolynomial.X 0 * J) := by
  rw [mvPolynomialInProof_16, eval_map, mvPolynomialInProof_26, eval₂_rename, show padicIntDistinct t ∘ finSuccEquiv n = t from funext fun i => by simp [padicIntDistinct]]
  rfl

end

def SSImpl {d e : Type} (h : MvPolynomial d ℂ) (𝒞 : Set ((d → ℂ) × (e → ℂ))) (c₀ : toLexInProof g M) (R : Finset (toLexInProof g M))
    (u : toLexInProof g M → e) : Set (inrIdentitySubmodule g d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ submoduleInProof M c₀ R ∧
    elimSpanBound M c₀ R p.2.1 = fun o => o.elim (∏ c ∈ R, p.2.2 (u c))⁻¹ fun c => p.2.2 (u c)}

theorem linearIndependentIdentity (l2Impl : TendstoFilterCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (c2 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition) (d1 : SupIdentityCondition) (d2 : MapsToCondition)
    (pr : MvPolynomialSubgroupCondition_8) {𝒯} (lv : MatrixZModCondition g M 𝒯) {L : Type} [Field L] [CharZero L] {m n X Y a : ℕ} {I : CardZModCondition g M m} {c₀ R}
    {T : Fin (n + 1) → L} {ξ : Fin m → L} {J} {Q : MvPolynomialTotalDegreeCondition_2 (Option (Fin n)) (Fin m)} {𝒟}
    (q1Impl : ¬MvPolynomial.X 0 ∣ J) (sz : CardNatAbsCondition Y (mvPolynomialInProof_26 J)) (dg : J.totalDegree ≤ Y)
    (q3Impl : Q.h = mvPolynomialInProof_16 (mvPolynomialInProof_26 J) ^ (a + 1)) (q4Impl : ∀ k, (Q.P k).natDegree ≤ X) (hY : X ^ Fintype.card (Fin m) ≤ Y)
    (q6 : ∀ (σ : L ≃ₐ[submoduleMatrix_5 T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ subringInProof_12 T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * mvPolynomialInProof_8 T J) ^ k)
    (b : MvPolynomialMemEvalIsPrimeData Q 𝒟) (hD : ∀ p ∈ 𝒟, p.2 I.ζ = ex (1 / (8 * M ^ 2)) ∧ p ∈ MvPolynomialAevalCondition T ξ)
    (comapIffValuation : ∀ j, MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) (SSImpl (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) 𝒟 c₀ R (cond j I.u' I.u)) (subgroupInProof_6 g M)) {w₀ s₀}
    {v₀ : Bool → submoduleInProof_9 g} (h0 : ∀ j, (w₀, v₀ j, s₀) ∈ SSImpl (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) 𝒟 c₀ R (cond j I.u' I.u)) :
    ∃ 𝒮 Γ ρ, MvPolynomialSubmoduleSubgroupData I c₀ T ξ Y J 𝒮 Γ ρ ∧ (w₀, fromBlocksSym v₀, s₀) ∈ 𝒮 := by
  classical
  have h1 : ∀ {w}, eval w (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [q3Impl, map_pow]; exact pow_ne_zero _ h0
  obtain ⟨Γ', ρ, r1, r2, addBound, zMod_4⟩ := pr g _ _ _ _ _ (fun j => ⟨comapIffValuation j, fun p hp => hp.2.2.1.1⟩) fun x hx =>
    (b.inj c0 x (h1 hx)).imp fun W h => ⟨h.1, h.2.mono (by
      rintro y ⟨h, _, _, h'⟩; exact ⟨h, h'.2.1⟩)⟩
  obtain ⟨𝒮, hS, hExistsEqRightMvPolynomial⟩ := (exists_eq_right (p := fun S => MvPolynomialSubgroupMemZeroLocusData (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) S Γ')).2 r1
  have p2 : (w₀, fromBlocksSym v₀, s₀) ∈ 𝒮 := hExistsEqRightMvPolynomial.superset ⟨_, rfl, h0⟩
  obtain ⟨Γ, g1, g2, continuousLinearMapInProof⟩ := submoduleMembership_2 c2 withReducibleInProof_5 hS p2
  have sub := fun p (hp : p ∈ _) => hExistsEqRightMvPolynomial.subset (connectedComponentIn_subset 𝒮 (w₀, fromBlocksSym v₀, s₀) hp)
  obtain ⟨-, -, -, dbImpl⟩ := d2 g
  refine ⟨_, Γ, fun j => (ρ j).comp (Subgroup.inclusion g1), ⟨q1Impl, sz, dg, g2, fun p hp => ?_,
    fun γ p hp => ?_, isConnected_connectedComponentIn_iff.2 p2, ⟨fun p hp => (sub p hp).imp fun _ h => h.1,
      fun γ => r2 (Subgroup.inclusion g1 γ)⟩, fun γ hγ x y => ?_, fun j γ => subgroupIffCoreCondition.1 (addBound j _), fun w => ?_,
    fun p hp => ?_, q6⟩, mem_connectedComponentIn p2⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    exact e ▸ ((dbImpl v).2 fun j => (h j).2.2.1.1).1
  · obtain ⟨v, e, h⟩ := sub p hp
    have := fun j => ((withReducibleInProof_5 g (v j)).2 _ (((comapIffValuation j).mem _ (h j)).2 _ (addBound j (Subgroup.inclusion g1 γ)))).2.1
    simp only [linearIndependentIff, spanIff, inrIdentity, e, ((dbImpl v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 (Subgroup.inclusion g1 γ)),
      (dbImpl _).1]
    exact ⟨this false, this true⟩
  · obtain ⟨f1, f2, -⟩ := d1 g
    obtain ⟨φ, f3Impl, -, -, f4⟩ := f1 ℤ
    obtain ⟨i, p, rfl⟩ := f2 x
    obtain ⟨j, q, rfl⟩ := f2 y
    rw [r2 ⟨γ, g1 hγ⟩, ← f3Impl, ← map_one φ, ← map_sub, f3Impl, f4]
    split_ifs
    exacts [(subgroupIffCoreCondition.1 (addBound j _)).2 p q, dvd_zero _]
  · obtain ⟨F, f1, f2⟩ := mvPolynomialLeFinrank Q q4Impl w
    generalize connectedComponentIn 𝒮 _ = 𝒞 at sub continuousLinearMapInProof
    have epImpl := fun s => Classical.epsilon_spec (p := fun v => (w, v, s) ∈ 𝒞)
    refine ⟨(F.filter fun s => ∃ v, (w, v, s) ∈ 𝒞).image fun s => (Classical.epsilon fun v => (w, v, s) ∈ 𝒞, s),
      Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (f1.trans hY))),
      Finset.forall_mem_image.2 fun s hs => epImpl s (Finset.mem_filter.1 hs).2,
      fun q hq => ?_⟩
    have hq' := epImpl q.2 ⟨q.1, hq⟩
    obtain ⟨v, e, h⟩ := sub _ hq
    obtain ⟨v', e', h'⟩ := sub _ hq'
    choose δ s1 s2 using fun j => submoduleIdentity_183 l2Impl a2 j2Impl lv (h j).2.2.1 (h' j).2.2.1 ((h j).2.2.2.trans (h' j).2.2.2.symm)
    obtain ⟨γ, hγ⟩ := zMod_4 δ s1
    have : (Classical.epsilon fun v => (w, v, q.2) ∈ 𝒞, q.2) = inrIdentity γ.1 q := Prod.ext (e'.trans (by
      rw [inrIdentity, show q.1 = _ from e, ((dbImpl v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 γ)]
      exact congrArg fromBlocksSym (funext fun j => hγ j ▸ s2 j))) rfl
    exact ⟨γ.1, continuousLinearMapInProof _ γ.2 _ hq (this ▸ hq'), Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2
      ⟨f2 (h1 (h true).1) _ (b.root _ (h true).2.1), q.1, hq⟩, this⟩⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    refine ⟨?_, (hD _ (h true).2.1).2⟩
    simp only [linearIndependentIff, spanIff, e, (dbImpl _).1]
    exact ⟨(h _).2.2.1.1, (h _).2.2.1.1, (h _).2.2.1.2.1, (h _).2.2.1.2.1, (hD _ (h true).2.1).1, fun c =>
      ⟨(congrFun (h false).2.2.2 (some c)).symm, (congrFun (h true).2.2.2 (some c)).symm⟩⟩

theorem evalEqFderiv (l2Impl : TendstoFilterCondition) (a2 : SiegelModularVarieties.submoduleMatrix_4) (j2Impl : SequenceOfBlowupsCondition.NumberFieldIsCMCondition) (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (c0 : SequenceOfBlowupsCondition.addSubgroupToAffine) (caImpl : SequenceOfBlowupsCondition.SubmoduleCharZeroCondition_2) (c2 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition) (prodEqMul : SequenceOfBlowupsCondition.AlgebraicNumbersIsCMCondition) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring)
    (matrixInProof_30 : IntegralClosureBounds.PtsMatrixCondition) (d1 : SupIdentityCondition) (d2 : MapsToCondition) (pr : MvPolynomialSubgroupCondition_8) (eqn : SubringMvPolynomialCondition_3) (re : MvPolynomialCardCondition) (aevalNeEval : CharZeroIsAlgClosedCondition_11) (op : CharZeroIsAlgClosedCondition_5) : SubringCharZeroCondition :=
    fun g M m n lv => by
  classical
  choose 𝓔 E1Impl E2 using eqn g M lv
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨matrixInProof_11, R⟩ := re m
  obtain ⟨c, Eq⟩ := aevalNeEval n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((atTopSubmodule (MvPolynomial.X (none : Option (toLexInProof g M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => atTopSubmodule f))
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * matrixInProof_11), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D hZImpl => ?_⟩
  have x2Impl := D.two
  have finsuppAntidiagIffDegree : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * matrixInProof_11) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := mulMemAMembershipMem D.mod
  have MvPolynomialCondition_2 : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have polynomialInProof : ∀ j, cond j τ' τ ∈ pNeEval g ∧ spanBound M (cond j τ' τ) c₀ ≠ 0 ∧
      matrixIdentity_3 M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have hLocIdentity_2 := D.loc.2.2.2.2.1
  obtain ⟨y1Impl, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self x2Impl).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : toLexInProof g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (x2Impl.trans xl) xl
    (pow_mul X _ matrixInProof_11 ▸ (finsuppAntidiagIffDegree (by omega)).trans hZImpl) _ (submoduleRename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q1Impl, q2Impl, q3Impl, q4Impl, q5, q6⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le x2Impl fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      finrankPos D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have pointSubmodule : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have hSubmoduleIdentity_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((submoduleInProof_10.X 0).mul q2Impl).mono (pointSubmodule.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := linearIndependentMemSubmodule matrixInProof_30 op D.mod (Q := Q) (fun φ i => q5 φ i _ (by
    simp [algebraMapInProof_2 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) MvPolynomialCondition_2 (sub_eq_zero.1 (by
      simpa using R I.u _ y1Impl (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, hLocIdentity_2, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, hBLeMax, hCLeMax⟩ := nz D.ty a1
  obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := prodEqMul g M 𝒯 lv c₀ T₀ ((hT _).2 hBLeMax)
  have n0 : ∀ p ∈ MvPolynomialAevalCondition T ξ, eval p.1 (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, evalEqAeval_3, map_mul, aeval_X, e, algebraMapInProof_2 φ (a1 _) (aevalMemAdjoin _ a1 G)] at h
    exact h2 _ ▸ hCLeMax φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have comapIffValuation := fun j => b.valuationIdentity_6 c0 caImpl withReducibleInProof_5 U (Γ := subgroupInProof_6 g M) (u1 ▸ inf_le_left) (by
    rw [primrecGtUnpair, wittVector]; exact fun _ h _ h' => submoduleIdentity_183 l2Impl a2 j2Impl lv h h') q3Impl
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have analyticAtGtPolynomial : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => analyticAtGtPolynomial _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => analyticAtGtPolynomial _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← E1Impl c₀ _ (polynomialInProof j).1 (polynomialInProof j).2.1 f hf, (polynomialInProof j).2.2, ← hLocIdentity_2]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [mvPolynomialIdentity_3 φ a1, ← funext h2, valueEqZero_2, aeval_rename] at this
        rw [← this, ← hLocIdentity_2, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, hBLeMax, n0 p hp.2 h j⟩
      rw [primrecGtUnpair, wittVector]
      exact ⟨_, submoduleEqElim_8 j2Impl hBLeMax.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [primrecGtUnpair, wittVector] at comapIffValuation
  have p0 : (padicIntDistinct fun i => val ev (T i), S) ∈ MvPolynomialAevalCondition T ξ := ⟨ev, rfl, fun i => (D.mod.optionEquivLeftEqAeval i).symm⟩
  have p1' : eval (padicIntDistinct fun i => val ev (T i)) (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) ≠ 0 := fun h => q1Impl (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (hSubmoduleIdentity_4 Z ((finsuppAntidiagIffDegree (by omega)).trans hZImpl)) ((evalEqAeval_3 _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := linearIndependentIdentity l2Impl a2 j2Impl withReducibleInProof_5 c0 c2 d1 d2 pr lv q1Impl (size p1 (submoduleRename (hSubmoduleIdentity_4 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self x2Impl).le) (finsuppAntidiagIffDegree (Nat.le_add_right _ _))))
    ((p1 _ J _ _ q2Impl).1.trans (finsuppAntidiagIffDegree (by omega))) q3Impl q4Impl (finsuppAntidiagIffDegree (by rw [Fintype.card_fin]; omega)) q6 b
    (fun p hp => ⟨hp.1.trans hLocIdentity_2, hp.2⟩) comapIffValuation (v₀ := fun j => isTranscendenceBasisEqTrdeg (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, submoduleEqElim_8 j2Impl hBLeMax.1 (polynomialInProof j).1 (polynomialInProof j).2.1 (polynomialInProof j).2.2 (n0 _ p0 p1' j)⟩
  have dbImpl := ((d2 g).2.2.2 fun j => isTranscendenceBasisEqTrdeg (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (dbImpl false)).trans ((j2Impl g).1 τ D.loc.1),
    (congrArg sym (dbImpl true)).trans ((j2Impl g).1 τ' D.loc.2.1), rfl⟩

end SiegelModularVarieties.GaloisOrbitLemmas.I
