import P.MixedShimuraVarieties.MixedSiegelBounds.HImageDisjoint
import P.MixedShimuraVarieties.CutOutByForms.WIsLeast
import P.MixedShimuraVarieties.MixedSiegelBounds.IsDomainFiniteTypeCondition
import P.SiegelModularVarieties.UniformOptimalBounds.SpanBoundIndex

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties MvPolynomial Finset MixedSiegelBounds SiegelOptimalBounds SiegelOptimalBounds.U.SubringContainsSpecialLinear_4

theorem morSubalgebraEndGt {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : subringMvPowerSeries θ w ω W) : MvPolynomialUnivCondition θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, k1Impl, k2Impl⟩, p3Impl⟩, primrecGtPair⟩ := h c; ⟨P, p2, ⟨⟨k, k1Impl.trans (Nat.cast_le.1 p1), k2Impl⟩, p3Impl⟩, primrecGtPair⟩

theorem top (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (l : submoduleFrame) (g r M : ℕ) (lm : matrixInProof_25 g M) : submoduleInProof_32 M (detEqUniv g r) := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  obtain ⟨𝔭, -, h⟩ := (l.extInProof_3 g r).2.1
  obtain ⟨a, b, -⟩ := h _ ((l.extInProof_8 g r).2.1 τ hτ 0 0 Matrix.isSymm_zero).1
  have s := (lm.mvPolynomialEqAeval_2 r 𝔭 _ a).1
  rw [b] at s
  obtain ⟨T, -, e⟩ := s.1
  exact (Set.Subset.antisymm (fun _ m => (e.le m).1) fun p m => ⟨1, one_mem _, p, m, (hAddIdentity_13.arithmeticActionEqLinearMap l2Impl p).symm⟩ :
    fixedFieldMemIcc (subgroupInProof_5 g r M) (detEqUniv g r) = detEqUniv g r) ▸ s

theorem traceIdentity_3 (fx : subgroupRingAut) (l1 : coefficientNormImpl) (l : submoduleFrame) (minpolyIdentity : OptimalSubvarieties.CharZeroCardCondition) : SubringContainsSpecialLinear_4 := by
  rintro g r M b f lv hb hn hd f1 pairIdentity mulIdentity_5 δ V ⟨𝒢, g1, hV⟩
  obtain ⟨⟨𝒯, hM⟩, -⟩ := minpolyIdentity g r M _ _ lv.good
  have hE := A.cardInProof_33 fx hM (top l1 fx.coeffX l g r M lv) (Nat.add_le_add_right hn 2) (A.MvPolynomialUnivCondition.mono hd (Nat.le_add_right b 2))
  have b1Impl : (b + 2) ^ A.kkImpl (Fintype.card (elimAddCases g r M)) + 1 ≤ E 1 b := integralBoundEqMin hb (Le.add (Le.pow (Le.add (.subInProof_2 le_rfl) .ackBound)
    (Le.mul (Le.pow .ackBound (Le.mul (Le.add (.subInProof_2 hn) .ackBound) (Le.add (.subInProof_2 hn) .ackBound))) (Le.pow (Le.add (.subInProof_2 hn) .ackBound) .ackBound))) .ackBound)
  generalize (b + 2) ^ A.kkImpl (Fintype.card (elimAddCases g r M)) = b₀ at hE b1Impl
  have e := Fintype.equivFin (elimAddCases g r M)
  generalize Fintype.card (elimAddCases g r M) = n at e hn
  have hLogEqLogNatCastNonneg_3 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (stepIffWIdentityLe 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (rBound 1 x).trans (pairIdentity _)
  have b2Impl := rBound 1 b
  have u := ackBound hb hn hLogEqLogNatCastNonneg_3 f2 (b2Impl.trans (Nat.le_add_left _ δ))
  have b0Impl : 65536 ≤ b := hb
  have sY : ∀ W, NcardUnivCondition M V W → W ⊆ detEqUniv g r := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q q1Impl q2Impl q3Impl using fun W (h : NcardUnivCondition M V W) => coneImpl fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, NcardUnivCondition M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, ModularOptimalSubvarieties.subringInProof_3 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | NcardUnivCondition M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a4Impl =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a4Impl W h l⟩⟩
  obtain ⟨t1, t2, t3Impl⟩ := ModularOptimalSubvarieties.replaceLeSelfPowMap (ModularOptimalSubvarieties.relLiftMap ModularOptimalSubvarieties.genSubmodule ModularOptimalSubvarieties.liftInProof_9) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | NcardUnivCondition M V W}) (by omega) (by omega) hLogEqLogNatCastNonneg_3 f2 (Set.forall_mem_image.2 q1Impl) fun d p hd hp hR => by
      by_cases ex : ∃ W, NcardUnivCondition M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w1Impl, w2Impl⟩ := ex
      obtain ⟨τ, hτ⟩ := w1Impl.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := existsIdealMvPolynomial fx hM hE (b1Impl.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ w1Impl hτ) w2Impl.le
        (q3Impl _ w1Impl)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (q2Impl W h) (q3Impl W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, k1Impl, k2Impl⟩, -⟩, ⟨σ, s1, s2⟩, s3Impl⟩ := mulIdentity_5 _ V' v1 (A.MvPolynomialUnivCondition.mono (morSubalgebraEndGt v3) (rBound 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k k2Impl).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (k2Impl.totalDegree_le.trans k1Impl)) (by omega) fun W h l => (q3Impl W h Θ k k2Impl).2 ?_
        have c1 : W ⊆ V' := gNeSpan v1.1 h.1.1 fun Q k a b => (q3Impl W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine s3Impl W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (xLeY (q2Impl W h) (q3Impl W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, k2Impl⟩, -⟩ := g1 P a
        exact (v2 P k k2Impl).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1Impl, k2Impl⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2Impl.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (q3Impl W h P k k2Impl).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, submoduleInProof_32 M W → submoduleInProof_32 M W' → SrcCompatAevalIffTgtData (co M) e r W → SrcCompatAevalIffTgtData (co M) e r W' → W = W' := fun a b c d =>
    (gNeSpan b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (gNeSpan a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | NcardUnivCondition M V W} := fun W h W' h' z => eq h.1 h'.1 (q3Impl W h) (z ▸ q3Impl W' h')
  have primrecGtUnpair : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (rBound 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u primrecGtUnpair ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := existsIdealMvPolynomial fx hM hE (b1Impl.trans ((Nat.le_add_left _ _).trans primrecGtUnpair)) e (q1Impl W h) (ModularOptimalSubvarieties.R.unfoldInProof_5
    ((Nat.le_self_pow (by positivity) _).trans u) (t3Impl _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (q3Impl W h)
  · exact absurd (a3 _ W (sY W h) (q2Impl W h) (q3Impl W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (q3Impl W h) v2
    exact morSubalgebraEndGt v3

theorem formsEqEvalIff {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) (K : Set ℂ) :
    F.mvPolynomialIsHomogeneous_3 θ' K = F.mvPolynomialIsHomogeneous_3 θ K := by
  have k : ∀ {κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ), (∀ p i, θ' p i = θ p (e i)) →
      F.mvPolynomialIsHomogeneous_3 θ' K ⊆ F.mvPolynomialIsHomogeneous_3 θ K := by
    rintro κ κ' θ θ' e h _ ⟨k, P, a, b, rfl⟩
    refine ⟨k, rename e P, a.rename_isHomogeneous, fun m => ?_, _root_.funext fun p => by
      rw [eval_rename]; exact congrArg (eval · P) (_root_.funext (h p))⟩
    obtain ⟨m, rfl⟩ := Finsupp.mapDomain_surjective e.surjective m
    rw [coeff_rename_mapDomain _ e.injective]; exact b m
  exact (k e h).antisymm (k e.symm fun p i => by rw [h, e.apply_symm_apply])
theorem evalRoot {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) {w ω : ℕ}
    {W : Set A} (d : MvPolynomialUnivCondition θ' w ω W) : MvPolynomialUnivCondition θ w ω W := fun c =>
  let ⟨P, a, b, z⟩ := d (e.symm ∘ c)
  ⟨P, a, b, fun p m => (congrArg (eval · P) (_root_.funext fun i => by simp [h])).trans (z p m)⟩
theorem existsGoodMatrixGt (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) {g r M R : ℕ} (lm : matrixInProof_25 g M) (hAckBound : ContainsSpecialLinearImpl R) (finiteTypeEqSpec : repEqTop g r M R) :
    ∃ (D : distLeAdd g r M ⊥) (e : Fin D.n ≃ elimAddCases g r M), MatrixPosCardBitsData D (E 1 R) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  obtain ⟨⟨𝒯, hM⟩, -⟩ := b.conjInProof_5 g r M _ _ lm.good
  obtain ⟨D, e, d1, d2⟩ := MixedSiegelBounds.BaseSubalgebraCondition.matrixGt_7 l.extInProof_3 (b.extInProof_2 g r M _ _ lm.good) hM
  refine ⟨D, e, ⟨⟨finiteTypeEqSpec.1.trans (rBound 1 R), finiteTypeEqSpec.2.trans (rBound 1 R)⟩, (MixedSiegelBounds.BaseSubalgebraCondition.nLePow_8 (δ := 0) hAckBound (Nat.le_of_add_right_le finiteTypeEqSpec.2)
    (Nat.le_of_add_left_le finiteTypeEqSpec.2) ((rBound 95 M).trans finiteTypeEqSpec.1) (Nat.zero_le _) ?_).1,
    fun i => (d1 i).trans_le (le_trans (by norm_num) (hAckBound.E 1)), bot_le⟩, d2⟩
  exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).trans_le (MixedSiegelBounds.BaseSubalgebraCondition.cardLePow_10 g r M)

theorem box (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 1 + 2 ^ Z) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, submoduleInProof_39 Z f → f ∈ s := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (Z + 1)) → ℤ := fun f m => f.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have inj : Set.InjOn φ {f | submoduleInProof_39 Z f} := fun f hf f' hf' h => MvPolynomial.ext _ _ fun m => by
    by_cases z : ∀ i, m i < Z + 1
    · simpa [φ] using congrFun h fun i => ⟨m i, z i⟩
    · obtain ⟨i, hi⟩ := not_forall.1 z
      have : ∀ f : MvPolynomial σ ℤ, submoduleInProof_39 Z f → f.coeff m = 0 := fun f h => by_contra fun n => hi (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i (mem_support_iff.2 n)).trans ((degreeOf_le_totalDegree f i).trans h.1)))
      rw [this f hf, this f' hf']
  have mp : ∀ f ∈ {f | submoduleInProof_39 Z f}, φ f ∈ ((Fintype.piFinset fun _ => Icc (-2 ^ Z : ℤ) (2 ^ Z) :
      Finset ((σ → Fin (Z + 1)) → ℤ)) : Set ((σ → Fin (Z + 1)) → ℤ)) :=
    fun f h => mem_coe.2 <| Fintype.mem_piFinset.2 fun m => mem_Icc.2 (abs_le.1 (h.2 _))
  have fin := Set.Finite.of_injOn mp inj (finite_toSet _)
  refine ⟨fin.toFinset, ?_, fun f h => fin.mem_toFinset.2 h⟩
  rw [← Set.ncard_eq_toFinset_card _ fin]
  refine (Set.ncard_le_ncard_of_injOn φ mp inj (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (Int.toNat_le.2 (by push_cast; omega)) _

theorem powBoundInProof_1328 {R w : ℕ} (hAckBound : ContainsSpecialLinearImpl R) (hw : w ≤ R) :
    (R + R * (w + 2)) * (2 ^ R + 1 + 2 ^ R) ^ (R + 1) ^ (w + 2) ≤ E 1 R := by
  have a : ∀ i, Le i R R := fun _ => Le.subInProof_2 le_rfl
  have c : ∀ i, Le (i + 1) R (w + 2) := fun _ => Le.add (.subInProof_2 hw) .ackBound
  have d : ∀ i, Le (i + 2) R (2 ^ R) := fun i => Le.pow .ackBound (a i)
  have h : Le 7 R _ := ((a 5).add ((a 4).mul (c 3))).mul
    ((((d 0).add (Le.ackBound (a := 1))).add (d 1)).pow (((a 1).add (Le.ackBound (a := 1))).pow (c 1)))
  exact integralBoundEqMin hAckBound h.mono

theorem subringInProof_8 (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (p2 : IntegralClosureBounds.BinaryPolynomialImpl) : IdealMvPolynomialCondition := by
  intro z g M lv lm r w R finiteTypeEqSpec hw
  classical
  have hAckBound : ContainsSpecialLinearImpl R := (lv.arithmeticAllDegreesForm_3.E 95).mono finiteTypeEqSpec.1
  obtain ⟨D, e, mulEqCard, d2⟩ := existsGoodMatrixGt l b lm hAckBound finiteTypeEqSpec
  obtain ⟨s₀, s1, s2⟩ := box (Fin (w + 2)) R
  obtain ⟨s, s3Impl, s4Impl⟩ : ∃ s : Finset (MvPolynomial (Fin (w + 2)) ℤ), s.card ≤ s₀.card ∧
      ∀ f, f ∈ s ↔ f ≠ 0 ∧ submoduleInProof_39 R f ∧ ∃ k, f.IsHomogeneous k :=
    ⟨s₀.filter _, card_filter_le _ _, fun f => mem_filter.trans (and_iff_right_of_imp fun h => s2 f h.2.1)⟩
  choose! k hk using fun f (h : f ∈ s) => ((s4Impl f).1 h).2.2
  let 𝒢 := Set.range fun c : Fin (w + 2) → elimAddCases g r M =>
    (rename (Sum.inr ∘ e.symm ∘ c) (∏ f ∈ s, f) : MvPolynomial (Fin 0 ⊕ Fin D.n) ℤ)
  have pr : MatrixAttributeFromColsData (E 1 R) 𝒢 := by
    rintro _ ⟨c, rfl⟩
    refine ⟨matrixInProof_46 (b := (R + R * (w + 2)) * s.card) (fun t ρ r1 r2 => ?_) ((Nat.mul_le_mul_left _ (s3Impl.trans s1)).trans ?_),
      ∑ f ∈ s, k f, fun m' hm => ?_⟩
    · rw [aeval_rename, map_prod, norm_prod, pow_mul, pow_mul, ← mul_pow, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun f hf => (p2 _ f R (2 ^ R) ((s4Impl f).1 hf).2.1.1
        (fun m => by exact_mod_cast ((s4Impl f).1 hf).2.1.2 m) _ ρ r1 fun i => r2 _).trans ?_
      have : (R : ℝ) + 1 ≤ 2 ^ R := by exact_mod_cast Nat.lt_two_pow_self
      rw [Fintype.card_fin, pow_add (2 : ℝ), pow_mul, mul_comm ((2 : ℝ) ^ R)]
      have p : (0 : ℝ) ≤ 2 ^ R := pow_nonneg zero_le_two R
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg R) zero_le_one) this _) p)
        (pow_le_pow_right₀ r1 (Nat.le_add_right _ _)) (pow_nonneg (zero_le_one.trans r1) R) (mul_nonneg (pow_nonneg p _) p)
    · rw [Fintype.card_fin]
      exact powBoundInProof_1328 hAckBound hw
    · obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      rw [← IsHomogeneous.prod s (fun f => f) k hk h₀, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
      rfl
  have eZ : ∀ a, ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a = subringDepGt g r M w R := fun a => Set.ext fun T => and_congr_right fun _ => by
    refine Set.forall_mem_range.trans (forall_congr' fun c => ?_)
    rw [aeval_rename, map_prod, prod_eq_zero_iff, show Sum.elim a (D.θ T) ∘ Sum.inr ∘ e.symm ∘ c = co M T ∘ c from
      _root_.funext fun i => by simp [d2]]
    simp only [s4Impl, and_assoc]
  refine ⟨formsEqEvalIff e d2 _ ▸ eZ _ ▸ (A.mvPolynomialCastRingHom_2 pr F.AlgebraicNumbersImpl Fin.elim0).nontrivialTensorProduct subset_rfl, ?_⟩
  obtain ⟨ω, a1, a2, a3, a4Impl⟩ := z g M lv r ⊥ D _ mulEqCard 0 (Nat.zero_le _) 𝒢 pr Fin.elim0 1 0
    ⟨⊥, {}, Fin.elim0, IntermediateField.finrank_bot.le, fun i => i.elim0, by simp [ThetaGaloisOrbits.ht]⟩
  rw [eZ, show F.isHomogeneousIdentity D.θ = F.isHomogeneousIdentity (co M) from formsEqEvalIff e d2 _] at a2 a3 a4Impl
  rw [addIdentity_3] at a1
  have h : ω ≤ E (700 * ((g + r) ^ 2 + 3)) R := by
    refine le_trans ?_ ((polynomialIdentity_2 hAckBound (Le.pow (Le.ackBound (a := 3)) (Le.subInProof_2 (le_refl (E (600 * ((g + r) ^ 2 + 3) + 1) R))))).trans
      (monotoneNatOfLeSuccXBoundLe (by omega) R))
    generalize E (600 * ((g + r) ^ 2 + 3) + 1) R = c at a1
    norm_num at a1
    exact_mod_cast a1
  exact ⟨a2, a3.trans h, fun W m => A.MvPolynomialUnivCondition.mono (evalRoot e d2 (a4Impl W m).1) h⟩

end OptimalSubvarieties.matrixInProof_45
