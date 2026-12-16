import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.AnalyticGerms.Pre

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.SetOfForallSumEqZeroIffOfNonnegTheory
open Matrix Complex MvPolynomial Filter Topology SiegelModularVarieties
open SiegelOptimalBounds (StdElimCondition SubmoduleSubmoduleExtCondition submoduleExt SubmoduleCardCondition_13 Le)
open SiegelModularVarieties.N (MatrixDiagonalCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem existsMatrix_19 {ι : Type} [Fintype ι] (U : Submodule ℂ (ι → ℂ)) : ∃ a : Matrix ι ι ℂ, ∀ x, a *ᵥ x = 0 ↔ x ∈ U := by
  classical
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (LinearMap.id - U.subtype ∘ₗ π), fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => h.symm.subst (motive := (· ∈ U)) (π x).2, fun h => (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, h⟩)).symm⟩
theorem idealInclusion {α β : Type} {s : Finset α} (t : Finset β) (f : α → β) (h : ∀ a ∈ s, f a ∈ t) {n : ℕ}
    (k : ∀ Q ⊆ s, (∀ x ∈ Q, ∀ x' ∈ Q, f x = f x') → Q.card ≤ n) : s.card ≤ n * t.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to h n fun y _ => k _ (Finset.filter_subset _ _)
    fun x m x' m' => (Finset.mem_filter.1 m).2.trans (Finset.mem_filter.1 m').2.symm
variable (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (padicIntDistinct : ModularOptimalSubvarieties.SubmoduleCardCondition_6)
include casesOnInProof_4 padicIntDistinct
theorem topEqAlg {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] {c D : ℕ} {K : MaxSynthPendingDepthDifferentiableTheory.MvPolynomialSubringCondition c} {L : List (MaxSynthPendingDepthDifferentiableTheory.submoduleInProof_4 κ)} (ok : K.ok (2 * D) L)
    {H : ν → submoduleExt κ} (h : ∀ a, StdElimCondition L D (H a)) (z : {x | ∀ a, H a x = 0}.Countable) (P : Finset (κ → ℝ))
    (hP : ∀ x ∈ P, ∀ a, H a x = 0) : P.card ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (c + 11) (2 * D) := by
  have w := fun a => ((casesOnInProof_4 κ L D 0 _ 0).2.2.1 (h a)).2.2.2
  have cl : IsClosed {x | ∀ a, H a x = 0} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_eq (((w a).2.2 _ (K.out ok).2.2.1).1 0).continuous continuous_const
  have e : ∀ x, (∑ a, fun x => ‖H a x‖ ^ 2) x = 0 ↔ x ∈ {x | ∀ a, H a x = 0} := fun x => by
    rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp
  replace hP : ↑P ⊆ {x | ∀ a, H a x = 0} := hP
  generalize {x | ∀ a, H a x = 0} = Z at *
  have k : ∀ Q : Finset (κ → ℝ), ↑Q ⊆ {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p} → Q.card ≤ MaxSynthPendingDepthDifferentiableTheory.iteratedTower (c + 11) (2 * D) := fun Q hQ => by
    have := padicIntDistinct c K κ (2 * D) L (∑ a, fun x => ‖H a x‖ ^ 2) ∅ 1 Q ⟨ok, sum_mem fun a _ => (w a).1, le_rfl,
      fun p => ⟨C ((∑ a, fun x => ‖H a x‖ ^ 2) p), (totalDegree_C _).trans_le (Nat.zero_le _), fun x => by
        rw [Finset.piecewise_empty, eval_C]⟩, fun p m => ⟨(e p).2 (hQ m).1, fun _ u => absurd u (Finset.notMem_empty _), fun p' _ =>
          ⟨fun _ _ => by
            rw [Finset.piecewise_empty]
            exact (hQ m).2.mono fun x u v _ i _ => congrFun (u ((e x).1 v)) i, fun u => funext fun i => u i (Finset.notMem_empty i)⟩⟩⟩
    rwa [Real.one_rpow, mul_one, Finset.card_empty, zero_add, Nat.cast_le] at this
  have f : {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p}.Finite := by_contra fun n =>
    let ⟨Q, u, v⟩ := Set.Infinite.exists_subset_card_eq n (MaxSynthPendingDepthDifferentiableTheory.iteratedTower (c + 11) (2 * D) + 1)
    Nat.not_succ_le_self _ (v.ge.trans (k Q u))
  have := cl.completeSpace_coe
  have := z.to_subtype
  refine k P fun p m => closure_minimal ?_ (f.isClosed.preimage continuous_subtype_val) (dense_iUnion_interior_of_closed
    (fun q : Z => isClosed_singleton (x := q)) (Set.iUnion_of_singleton Z) ⟨p, hP m⟩)
  refine Set.iUnion_subset fun q y u => ?_
  obtain rfl : y = q := interior_subset (s := {q}) u
  rw [mem_interior_iff_mem_nhds, nhds_subtype] at u
  exact ⟨y.2, ((eventually_comap (p := (· = y))).1 u).mono fun x u m => congrArg Subtype.val (u ⟨x, m⟩ rfl)⟩

theorem chartImpl (l1 : coefficientNormImpl) {g M b₁ b : ℕ} (t : SubmoduleCardCondition_13 g M b₁) (hb : b₁ ≤ b) (hg : g ≤ b) (v : DerivationConstLinOrdCases g ℝ) (N : ℝ) (U : Submodule ℂ (toLexInProof g M → ℂ))
    (z : {σ ∈ pNeEval g | eNNRealIdentity v (ofRealIdentity σ) = N • ofRealIdentity σ ∧ spanBound M σ ∈ U}.Countable) (P : Finset (Pt g))
    (hP : ∀ σ ∈ P, MatrixDiagonalCondition σ ∧ eNNRealIdentity v (ofRealIdentity σ) = N • ofRealIdentity σ ∧ spanBound M σ ∈ U) : P.card ≤ SiegelOptimalBounds.iteratedTower 25 (2 * (1 + b + 2 * (b * b))) := by
  classical
  obtain ⟨J, _, _, L, K, τ, s, c1, c2, -, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound⟩ := t
  obtain ⟨a, ha⟩ := existsMatrix_19 U
  have al := MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1
  have ok := c2 (J ⊕ idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) .inl (2 * (1 + b + 2 * (b * b))) (by omega) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul hg hg])
  have pl : ∀ f, StdElimCondition L b₁ f → StdElimCondition (L.map (MaxSynthPendingDepthDifferentiableTheory.pull (Function.Embedding.inl (β := idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)))) b₁ fun x => f (x ∘ .inl) := fun f u =>
    ⟨(al J L 0 b₁).2.2.1 _ _ _ u.1, (al J L 0 b₁).2.2.1 _ _ _ u.2⟩
  generalize L.map (MaxSynthPendingDepthDifferentiableTheory.pull (Function.Embedding.inl (β := idealMvPowerSeries_2 g × idealMvPowerSeries_2 g))) = L' at ok pl
  obtain ⟨D, hD, d1⟩ : ∃ D, 1 + b + 2 * (b * b) = D ∧ 1 + b₁ ≤ D := ⟨_, rfl, by omega⟩
  rw [hD] at ok ⊢
  have co : ∀ q, StdElimCondition L' 1 fun x => (x (.inr q) : ℂ) := fun q => by
    simpa only [eval_X] using (casesOnInProof_4 _ L' 1 0 0 0).2.1 _ ((al _ L' 0 1).2.2.2.2.1 (X (.inr q)) (totalDegree_X _).le)
  have cs := fun D z => (casesOnInProof_4 _ L' D 0 0 0).1 z
  have mu : ∀ {n n' f f'}, StdElimCondition L' n f → StdElimCondition L' n' f' → n + n' ≤ D → StdElimCondition L' D fun x => f x * f' x := fun {n n' f f'} u w le =>
    ((casesOnInProof_4 _ L' (n + n') D _ 0).2.2.1 (((casesOnInProof_4 _ L' n n' f f').2.2.1 u).2.2.1 w)).1 le
  have ad : ∀ {f f'}, StdElimCondition L' D f → StdElimCondition L' D f' → StdElimCondition L' D fun x => f x + f' x := fun {f f'} u => ((casesOnInProof_4 _ L' D 0 f f').2.2.1 u).2.1
  have injectiveIdentity : ∀ {ι : Type} [Fintype ι] {f : ι → submoduleExt _}, (∀ i, StdElimCondition L' D (f i)) → StdElimCondition L' D fun x => ∑ i, f i x := fun {ι _ f} u => by
    have := Finset.sum_induction (s := Finset.univ) f (StdElimCondition L' D) (fun _ _ => ad) (cs D 0) fun i _ => u i
    rwa [Finset.sum_fn] at this
  have om : ∀ p j, StdElimCondition L' b₁ fun x => fromRows (τ (x ∘ .inl)) (1 : Pt g) p j := Sum.rec (fun i j => pl _ (dvdRflMk i j)) fun i j => cs _ ((1 : Pt g) i j)
  obtain ⟨H, h1, h2⟩ : ∃ H : (idealMvPowerSeries_2 g × Fin g) ⊕ (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ⊕ toLexInProof g M → submoduleExt (J ⊕ idealMvPowerSeries_2 g × idealMvPowerSeries_2 g), (∀ k, StdElimCondition L' D (H k)) ∧ ∀ x,
      (∀ k, H k x = 0) ↔ (of fun i j => x (.inr (i, j))) = ofRealIdentity (τ (x ∘ .inl)) ∧ eNNRealIdentity v (of fun i j => x (.inr (i, j))) =
        N • (of fun i j => x (.inr (i, j))) ∧ spanBound M (τ (x ∘ .inl)) ∈ U := by
    refine ⟨Sum.elim (fun p x => ∑ q, (x (.inr (p.1, q)) : ℂ) * fromRows (τ (x ∘ .inl)) (1 : Pt g) q p.2 +
        -I * fromRows (τ (x ∘ .inl)) (1 : Pt g) p.1 p.2) (Sum.elim (fun k x => ∑ q, (v k q : ℂ) * x (.inr q) + -(N : ℂ) * x (.inr k))
      fun k x => ∑ i, a k i * (s (x ∘ .inl) * spanBound M (τ (x ∘ .inl)) i)), ?_, fun x => ?_⟩
    · rintro (p | k | k)
      exacts [ad (injectiveIdentity fun q => mu (co _) (om _ _) d1) (mu (cs 1 _) (om _ _) d1),
        ad (injectiveIdentity fun q => mu (cs b₁ _) (co _) (by omega)) (mu (cs b₁ _) (co _) (by omega)), injectiveIdentity fun i => mu (cs 1 _) (pl _ (htFinrankBound i)) d1]
    rw [Sum.forall, Sum.forall, ← ((l1 g).1 _ (ofNatCond_2 _).1).2.2.2.2, ← U.smul_mem_iff (ofNatCond_2 (x ∘ .inl)).2, ← ha, OfRealFromRowsCondition, ← Matrix.ext_iff,
      ← Matrix.ext_iff, funext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (and_congr (forall₂_congr fun i j => ?_) Iff.rfl)
    · rw [Sum.elim_inl, neg_mul, add_neg_eq_zero]
      rfl
    · rw [Sum.elim_inr, Sum.elim_inl, neg_mul, add_neg_eq_zero, ← ofReal_inj]
      simp only [eNNRealIdentity, of_apply, Matrix.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul]
  choose! tt ht using fun p hp => dvdRflAlg p (hP p hp).1
  have := topEqAlg casesOnInProof_4 padicIntDistinct ok h1 (Set.MapsTo.countable_of_injOn (f := fun x => τ (x ∘ .inl))
    (t := {σ ∈ pNeEval g | eNNRealIdentity v (ofRealIdentity σ) = N • ofRealIdentity σ ∧ spanBound M σ ∈ U})
    (fun x u => let ⟨p, q, r⟩ := (h2 x).1 u; ⟨(ofNatCond_2 _).1, by rwa [← p], r⟩) (fun x u y w e => funext (Sum.rec (congrFun (ofNatCond e))
      fun q => congrFun₂ (((h2 x).1 u).1.trans ((congrArg ofRealIdentity e).trans ((h2 y).1 w).1.symm)) q.1 q.2)) z)
    (P.image fun σ => Sum.elim (tt σ) fun q => ofRealIdentity σ q.1 q.2) (Finset.forall_mem_image.2 fun σ m => (h2 _).2 (by
      rw [Sum.elim_comp_inl, ht σ m]
      exact ⟨rfl, (hP σ m).2⟩))
  rwa [Finset.card_image_of_injOn fun p m q m' e => (ht p m).symm.trans ((congrArg τ (funext fun i => congrFun e (.inl i))).trans
    (ht q m')), ← SiegelOptimalBounds.tailIdentity] at this
omit casesOnInProof_4 padicIntDistinct

theorem cmpUnit (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (expLeNorm : SubmoduleFinrankCondition) (addBound_3 : LieSubmoduleCondition) (mulVecLinArithmeticAction : SymplecticGroupSubDepCondition) : MvPolynomialEvalCondition_25 := fun casesOnInProof_4 padicIntDistinct g M b₀ b₁ b N 𝔥 σ G t h0 h1 leCiSupBddAboveRangeLe ad totalDegreeIffEval hN U F P hF hP => by
  classical
  have zilberPinkConjectureEqToL : ∀ x, x ∈ existsSurjectiveMapRingHom 𝔥 ↔ IntegralIdentityLogCondition 𝔥 x := fun x => ⟨fun ⟨u, _, v, w⟩ => ⟨u, ad.2.1, (((l1 g).1 x u).2.2.2.2 _).1 w ▸ v⟩,
    fun u => ⟨u.1, _, u.2.2, (((l1 g).1 x u.1).2.2.2.2 _).2 rfl⟩⟩
  have M0 : 0 < 8 * M ^ 2 := by have := G.aIdentity; positivity
  choose π ζ z1Impl _ z2Impl using G.base.mono
  replace z2Impl : ∀ γ : submoduleAddSubmonoid g, ∀ x ∈ pNeEval g, ∃ s : ℂ, s ≠ 0 ∧ (fun i => (ζ γ i)⁻¹ * spanBound M (arithmeticActionImpl γ.1 x) (π γ i)) = s • spanBound M x := fun γ x m =>
    let ⟨s, u, w⟩ := z2Impl γ x m
    ⟨s, fun e => pow_ne_zero _ (((l2Impl g).2.1 γ).2 x m).1 (by rw [← u, e, zero_pow (by omega)]), funext fun i => by
      rw [w, mul_comm s, mul_assoc, inv_mul_cancel_left₀ fun e => zero_ne_one (α := ℂ) (by rw [← z1Impl γ i, e, zero_pow M0.ne'])]
      rfl⟩
  choose! γ 𝔨 v k1Impl k2Impl k3 k4 k5 using fun x (m : x ∈ P) => show ∃ (γ : submoduleAddSubmonoid g) (𝔨 : Lie g) (v : DerivationConstLinOrdCases g ℤ), MatrixDiagonalCondition (arithmeticActionImpl γ.1 x) ∧
      (∀ p q, |(v p q : ℝ)| ≤ b * N ^ 2) ∧ (∀ Y, eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) Y = (N : ℝ) • Y ↔ Y ∈ submoduleInProof_2 𝔨) ∧ ofRealIdentity (arithmeticActionImpl γ.1 x) ∈ submoduleInProof_2 𝔨 ∧
        arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔥 x = submoduleSubmodule 𝔨 (arithmeticActionImpl γ.1 x) by
    have a := (zilberPinkConjectureEqToL x).1 (hP x m).1
    obtain ⟨γ, r⟩ := G.red.1 x a.1
    obtain ⟨u, -, w⟩ := mulVecLinArithmeticAction g _ ((l2Impl g).2.1 γ).1
    obtain ⟨𝔨, c⟩ := u 𝔥
    obtain ⟨-, w1Impl, w2Impl⟩ := w _ _ c
    obtain ⟨n, -, n1, n2Impl, -⟩ := w2Impl x a.1
    rw [← funext ((l2Impl g).1 γ.1)] at n n1 n2Impl
    replace n := n ⟨a.1, a.2.1, fun A u => ((expLeNorm g).2.2 𝔥).2.2.1 _ a.2.2 _ ((((expLeNorm g).2.2 𝔥).2.1 A).2 u)⟩
    obtain ⟨v, v1, v2⟩ := leCiSupBddAboveRangeLe 𝔨 _ N (G.red.2.1 _ r) n (w1Impl γ rfl N totalDegreeIffEval)
    obtain ⟨e1, e2, -⟩ := (addBound_3 g 𝔨 _ n).2.2.2.2.2 N v ⟨totalDegreeIffEval.1, v2⟩
    exact ⟨γ, 𝔨, v, r, v1, fun Y => ⟨fun e => ((submoduleInProof_2 𝔨).smul_mem_iff (Nat.cast_pos.2 totalDegreeIffEval.1).ne').1 (e ▸ e1 Y), e2 Y⟩, (n1 a).2.2, n2Impl⟩
  have g0Impl := G.subalgebraBound_2.trans h0
  have a : ∀ {n j}, n ≤ b → Le j b n := Le.subInProof_2
  have c3Impl : Le 4 b (2 * (1 + b + 2 * (b * b))) :=
    Le.mul Le.ackBound ((Le.add (j := 1) Le.ackBound (a le_rfl)).add (Le.mul Le.ackBound (Le.mul (j := 0) (a le_rfl) (a le_rfl))))
  have ofNatCond : Le (25 + 4) b (SiegelOptimalBounds.iteratedTower 25 (2 * (1 + b + 2 * (b * b)))) := fun B => (SiegelOptimalBounds.succPowLePowRightLe 25 (c3Impl B)).trans (SiegelOptimalBounds.addIdentity_19 25 4 b).le
  have ch := chartImpl casesOnInProof_4 padicIntDistinct l1 t h1 g0Impl
  generalize SiegelOptimalBounds.iteratedTower 25 (2 * (1 + b + 2 * (b * b))) = Δ at ofNatCond ch
  refine (idealInclusion (n := Δ) ((Fintype.piFinset fun _ => Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)) ×ˢ Finset.univ ×ˢ
      Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset)
    (fun x => (fun p : _ × _ => v x p.1 p.2, ⇑(π (γ x)), ζ (γ x))) (fun x m => Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun p => Finset.mem_Icc.2 (abs_le.1 ?_), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun i => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots M0).2 (z1Impl _ i))⟩⟩) fun Q hQ hQ' => ?_).trans ?_
  · have := (k2Impl x m p.1 p.2).trans (show (b : ℝ) * N ^ 2 ≤ b * b ^ 2 by gcongr)
    exact_mod_cast this
  · obtain rfl | ⟨x₀, m₀⟩ := Q.eq_empty_or_nonempty
    · exact Nat.zero_le _
    have q : ∀ x ∈ Q, x ∈ P ∧ v x = v x₀ ∧ ⇑(π (γ x)) = π (γ x₀) ∧ ζ (γ x) = ζ (γ x₀) := fun x m => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hQ' x m x₀ m₀)
      exact ⟨hQ m, Matrix.ext fun i j => congrFun e1 (i, j), Prod.mk.inj e2⟩
    have powMemAddSubmonoid := fun x m => z2Impl (γ x) x (hP x (q x m).1).1.1
    have p₀ := (q x₀ m₀).1
    have : Countable (matrixSymplecticGroup g ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have := ch ((v x₀).map Int.cast) N (U.comap (LinearMap.pi fun i => (ζ (γ x₀) i)⁻¹ • LinearMap.proj (π (γ x₀) i)))
      ((Set.countable_range fun p : submoduleAddSubmonoid g × F => arithmeticActionImpl (γ x₀).1 (arithmeticActionImpl p.1.1 p.2.1)).mono fun τ ⟨u1, primrecGtUnpair, wittVector⟩ => by
        obtain ⟨x, w, rfl⟩ := (k5 x₀ p₀).ge ⟨u1, sub_mem ((k3 x₀ p₀ _).1 primrecGtUnpair) (k4 x₀ p₀)⟩
        obtain ⟨s, s0, e⟩ := z2Impl (γ x₀) x w.1
        obtain ⟨y, y1Impl, y2, hRLeY⟩ := hF x ((zilberPinkConjectureEqToL x).2 ⟨w.1, ad.2.1, by simpa using add_mem w.2 ((zilberPinkConjectureEqToL _).1 (hP _ p₀).1).2.2⟩)
          ((U.smul_mem_iff s0).1 (e.subst (motive := (· ∈ U)) wittVector))
        obtain ⟨δ, -, rfl⟩ := G.base.sep y y2.1 x w.1 hRLeY
        exact ⟨(δ, ⟨y, y1Impl⟩), rfl⟩) (Q.image fun x => arithmeticActionImpl (γ x).1 x) (Finset.forall_mem_image.2 fun x m => by
        obtain ⟨u, e1, e2, e3Impl⟩ := q x m
        obtain ⟨s, -, e⟩ := powMemAddSubmonoid x m
        rw [← e1, ← e2, ← e3Impl]
        exact ⟨k1Impl x u, (k3 x u _).2 (k4 x u), e.symm.subst (motive := (· ∈ U)) (U.smul_mem s (hP x u).2.1)⟩)
    rwa [Finset.card_image_of_injOn fun x m x' m' e => (hP x (q x m).1).2.2 x' (q x' m').1 (by
      obtain ⟨⟨s, s0, u⟩, s', s1, u'⟩ := And.intro (powMemAddSubmonoid x m) (powMemAddSubmonoid x' m')
      rw [(q x m).2.2.1, (q x m).2.2.2, show arithmeticActionImpl (γ x).1 x = _ from e] at u
      rw [(q x' m').2.2.1, (q x' m').2.2.2, u] at u'
      exact ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul, u', inv_smul_smul₀ s1]⟩)] at this
  have c0 : Fintype.card (toLexInProof g M) ≤ b := by simpa [two_mul] using G.le.2.trans h0
  have c1 : Le 1 b (Fintype.card (idealMvPowerSeries_2 g)) := ((a g0Impl).add (a g0Impl)).lamInProof_2 (by simp)
  have c2 : Le 3 b (b * b ^ 2) := (a le_rfl).mul (Le.pow (j := 0) (a le_rfl) Le.ackBound)
  rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    show (Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)).card = b * b ^ 2 + b * b ^ 2 + 1 by rw [Int.card_Icc]; omega]
  refine SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin (G.factorialBound.mono h0) (Le.mono (j := 25 + 4 + 1) (Le.mul ofNatCond
    (Le.mono (j := 8) (Le.mul (((c2.add c2).add Le.ackBound).pow ((c1.mul c1).mul (c1.mul c1)).mono) (Le.mul ((a c0).pow (a c0))
      (Le.pow (j := 4) ?_ (a c0))))))))
  exact (Le.mul Le.ackBound (Le.pow (j := 1) (a (G.le.1.trans h0)) Le.ackBound)).lamInProof_2
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

end PureShimuraBounds.B.SetOfForallSumEqZeroIffOfNonnegTheory
