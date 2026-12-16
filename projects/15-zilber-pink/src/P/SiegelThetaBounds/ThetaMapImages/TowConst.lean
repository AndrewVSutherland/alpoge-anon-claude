import P.SiegelThetaBounds.ThetaMapImages.ValuationSubring2
import P.SiegelThetaBounds.IntegralClosureBounds.NatCastMemMultiset

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
open NumberField PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory Classical
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m₀ : ℕ}

theorem mulMemOfReal {n d A P : ℕ} {η : ℝ} (hValuePos_3 : 0 ≤ η) (BinaryPolynomialImpl : 2 ≤ P) (h : A = 2 * P * (n * d) + 1) :
    n * ((d : ℝ) * (η + 1) / A) ≤ (η / P + 1) / 2 := by
  have colIdentityMemValuationSubring : (2 : ℝ) ≤ P := by exact_mod_cast BinaryPolynomialImpl
  have e : η / P * P = η := div_mul_cancel₀ _ (by linarith)
  have a := div_nonneg hValuePos_3 P.cast_nonneg
  have b := mul_nonneg (n.cast_nonneg (α := ℝ)) d.cast_nonneg
  rw [← mul_div_assoc, div_le_iff₀ (by rw [h]; positivity), h]
  push_cast
  generalize η / P = q at e a
  subst e
  nlinarith [mul_nonneg b (show (0 : ℝ) ≤ P - 1 by linarith)]
def gAImpl (n d P : ℕ) : ℕ := 2 * P * (n * d) + 1
section
variable (loc : FrameConditionCondition) (hB : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldFinrankCondition_2) (hH : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCardCondition_5) (z : IsIntegralSubgroupCondition C ζ) (aevalIff_3 : ExpSymCharZeroCondition C) (G : subalgebraInProof_8 (Option (Fin (C.r 3)))) {Ψ : Finset G.K}
  {N e : ℕ} (inlInr_2 : 0 < N) (e0 : 0 < e) (hΨ : ∀ ψ ∈ insert 0 Ψ, ψ ∈ subringInProof_15 G.x) (constantCoeffEqAdd : ∀ o, G.M * G.ξ o ∈ insert 0 Ψ) {c₀ : Fin (C.r 3)} {p₀}
  (x0 : p₀ ∈ D.X) (n₀ : C.θ 3 p₀ c₀ ≠ 0) (hj : ∀ o, G.j (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p₀))
  (E : submoduleSubmoduleZMod (C.r 3) (↥(insert 0 Ψ) ⊕ Fin G.n) ↪ Fin m)
include loc hB hH z aevalIff_3 inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E
theorem valuationLtPow (tow : ∀ a, ∃ t : Fin G.n → G.K, DepCondition Ψ N e a t) : ∃ c : ℕ, ∀ y (k : snocLast) η U N₀ v (P : ℕ) (s : Finset ℕ) (pt : subringInProof_12 G.x →+* ℂ),
    C.subalgebraInProof k y → C.DerivationMvPolynomialCondition k y η → LieValuationPrimesCondition_3 D U y → D.AddSubmonoidFormIsHomogeneousData U N₀ v → 2 ≤ P → Module.finrank ℚ k ≤ P → C.θ 3 y c₀ ≠ 0 →
    (∀ o, val pt (G.ξ o) = o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) → (∀ ψ ∈ Ψ, val pt ψ ≠ 0) →
    (∀ p ∈ s, p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ O) ∧
      ∀ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) < 1) →
    PostCarrier (submoduleResidueField C ζ m₀ m c (P ^ c) η y v) (P ^ c) (η / P + (P ^ c : ℕ)) s := by
  choose cl hclImpl using addPos (m₀ := m₀) loc hB hH z aevalIff_3 G inlInr_2 e0 hΨ constantCoeffEqAdd x0 n₀ hj E
  obtain ⟨a, a0, ho, -, detIdentity_2⟩ := zeta z.1
  obtain ⟨F, hF⟩ : ∃ F : Finset G.K, ∀ b, b ∈ F ↔ b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ :=
    ⟨insert 0 Ψ ∪ Finset.univ.image G.ξ, fun b => by rw [Finset.mem_union]; simp⟩
  have totalDegreeGt : ∀ i, G.x i ∈ subringInProof_12 G.ξ := fun i => by
    obtain ⟨f, h⟩ := G.mNePolynomial i
    have := mul_mem (subringMembership_4 G.ξ (G.M : ℚ)⁻¹) (h ▸ aevalMemAdjoin (subringInProof_12 G.ξ) (aMembershipSubringMembershipMem _) f : (G.M : G.K) * G.x i ∈ subringInProof_12 G.ξ)
    rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 G.pos.ne')] at this
  have IsAlgebraicCoeffCondition : ∀ b : F, b.1 ∈ subringInProof_12 G.x ∧ b.1 ∈ subringInProof_12 G.ξ := fun b => ((hF _).1 b.2).elim (fun h => ⟨aMembership_6 (hΨ _ h), subringBound_11 totalDegreeGt (hΨ _ h)⟩)
    fun ⟨o, h⟩ => h ▸ ⟨G.aMembership o, aMembershipSubringMembershipMem _ o⟩
  obtain ⟨M, M0, hM⟩ := mulPos_2 (ι := F) Finset.univ (subringInProof_15 G.ξ) fun b => subringPos_2 (IsAlgebraicCoeffCondition b).2
  obtain ⟨q, Y, hq, rtImpl⟩ := evalEqZero_16 fun b : F => hM b (Finset.mem_univ b)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, ∀ t, (∀ i, t i ∈ Ψ) → cl t ≤ c₁ :=
    ⟨(Fintype.piFinset fun _ => Ψ).sup cl, fun t h => Finset.le_sup (Fintype.mem_piFinset.2 h)⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (Y + 1) * (a + 1) + M := ⟨_, rfl⟩
  have pd := (SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.idImpl.mul (.const a)).mul (.const (Y ^ Fintype.card F))
  have subringInProof_22 : ∀ {n d}, SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl n → SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl d → SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl fun P => gAImpl (n P) (d P) P := fun n d =>
    (((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const 2).mul .idImpl).mul (n.mul d)).add (.const 1)
  have pAImpl := subringInProof_22 (.const Ψ.card) (pd.mul (.const g))
  have pr := SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const (C.r 3 + 1)
  obtain ⟨c, hc⟩ := (((((SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.PbImpl.const m).mul ((pr.mul (pAImpl.add (.const 1))).mul ((pd.mul pAImpl).mul (.const g)))).add (pd.mul pAImpl)).add
    (pr.mul pAImpl)).add (subringInProof_22 (pAImpl.pow Ψ.card) ((pd.mul pAImpl).mul (.const g)))).add ((pAImpl.pow Ψ.card).add (.const (c₁ + (M * G.M + 1))))
  refine ⟨c + c₁, fun y k η U N₀ v P s pt hinImpl hs sumBound hpr BinaryPolynomialImpl hk n0 hp h0 hQ => ?_⟩
  replace hc := (hc P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c₁))
  beta_reduce at hc
  generalize P ^ (c + c₁) = B at hc ⊢
  have := hinImpl.2.1
  have : NumberField k := NumberField.of_module_finite ℚ _
  have hValuePos_3 := hs.1
  have coreInProof_2 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  replace rtImpl : ∀ b : F, q.eval₂ (mvPolynomialInProof_8 fun o : Option _ => o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ y)) (M * val pt b) = 0 := fun b => by
    have := SubringClassBasTheory.valuationEqOne_18 pt G.aMembership (mul_mem (natCast_mem _ M) (IsAlgebraicCoeffCondition b).1) (rtImpl b)
    rwa [funext hp, algebraMapInProof_2 pt (natCast_mem _ M) (IsAlgebraicCoeffCondition b).1, padicValNatIdentity] at this
  obtain ⟨k₀, _, l₀, aevalIdentity_14, r₀⟩ := detIdentity_2 k
  obtain ⟨k₁, _, l₁, mk, r₁⟩ := kLeFinrank_2 k₀ hq.1 (Option.forall.2 ⟨aevalIdentity_14, fun c => l₀ (hinImpl.2.2.2 c c₀)⟩) rtImpl
  replace r₁ := r₁.trans (Nat.mul_le_mul (r₀.trans (Nat.mul_le_mul_right a hk)) (Nat.pow_le_pow_left hq.2.1 _))
  generalize P * a * Y ^ Fintype.card F = d at hc r₁
  obtain ⟨t, idealInProof_2, t0, t1, t2⟩ := existsMvPolynomialMonic hs n0
  have hb : ∀ b, b ∈ insert 0 Ψ ∨ b ∈ Set.range G.ξ → val pt b ∈ k₁ ∧ ∀ (k' : snocLast) [NumberField k'], k₁ ≤ k' → ∀ x : k',
      x = val pt b → Height.logHeight₁ x ≤ Module.finrank ℚ k' * (g * (η + 1)) := fun b h => by
    have i := mul_mem (inv_mem (natCast_mem k₁ M)) (mk ⟨b, (hF b).2 h⟩)
    rw [inv_mul_cancel_left₀ coreInProof_2] at i
    have l := le_add_of_nonneg_right (a := η) a.cast_nonneg
    obtain ⟨u1, primrecGtUnpair⟩ := oneLeExpExp hq (hValuePos_3.trans l) t0 (rtImpl ⟨b, (hF b).2 h⟩) (t1.mono l) (Option.forall.2 ⟨t1.mul ho, fun c => (t2 c).mono l⟩)
    have wittVector : IsOpenAnalyticOnNhdCondition M M := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := M), fun σ => by
      rw [map_natCast, Complex.norm_natCast]; linarith [Real.add_one_le_exp M]⟩
    have u4 : ((Y + 1 : ℕ) : ℝ) * (η + a + 1) + M ≤ g * (η + 1) := by
      rw [hg]; push_cast
      nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ Y + 1 by positivity) a.cast_nonneg) hValuePos_3, mul_nonneg M.cast_nonneg hValuePos_3]
    exact ⟨i, fun k' _ le x e => heightLeFinrank_5 x (mul_mem (pow_mem (le (l₁ (l₀ idealInProof_2))) Y) (natCast_mem k' M)) (mul_ne_zero (pow_ne_zero Y t0) coreInProof_2)
      ((u1.mul wittVector).mono u4) (by rw [e, mul_assoc]; exact primrecGtUnpair.mono ((le_add_of_nonneg_right M.cast_nonneg).trans u4))⟩
  obtain ⟨f, hf⟩ : ∃ f : Ψ → k₁, ∀ ψ, (f ψ : ℂ) = val pt ψ := ⟨fun ψ => ⟨_, (hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).1⟩, fun _ => rfl⟩
  have pairIdentity : ∀ ψ, f ψ ≠ 0 := fun ψ e => h0 ψ ψ.2 ((hf ψ).symm.trans (congrArg Subtype.val e))
  have b1Impl := mulMemOfReal (n := Ψ.card) (d := d * g) hValuePos_3 BinaryPolynomialImpl (A := gAImpl _ _ P) rfl
  have A0Impl : 0 < gAImpl Ψ.card (d * g) P := Nat.succ_pos _
  generalize gAImpl Ψ.card (d * g) P = A at hc b1Impl A0Impl
  have b2Impl := mulMemOfReal (n := A ^ Ψ.card) (d := d * A * g) hValuePos_3 BinaryPolynomialImpl (A := gAImpl _ _ P) rfl
  have A1 : 0 < gAImpl (A ^ Ψ.card) (d * A * g) P := Nat.succ_pos _
  generalize gAImpl (A ^ Ψ.card) (d * A * g) P = A' at hc b2Impl A1
  let ex : (Ψ → Fin A) → G.K → ℕ := fun a ψ => if h : ψ ∈ Ψ then a ⟨ψ, h⟩ else 0
  refine (PostCarrier.instLogDetMax_2 (· ∣ M * G.M) (M * G.M).cast_nonneg (by positivity)
    (fun s h => logLeC (Nat.mul_pos M0 G.pos) s fun p b => ⟨(hQ p (h p b).1).1, (h p b).2⟩) fun s₁ _ h₁ =>
    PostCarrier.instLogDetMax_2 (fun p => ∃ ψ, SubmoduleEvalCondition k₁ (f ψ) A p) (b := (η / P + 1) / 2) (b' := (η / P + 1) / 2) (n := B) (by positivity) (by positivity)
      (fun s h => (valuationIdentity_6 (fun ψ => SubmoduleEvalCondition k₁ (f ψ) A) (fun _ => (d * g : ℕ) * (η + 1) / A) s (fun p b => (h p b).2) fun ψ => logLePow_3 hB A0Impl
        (((hb ψ (.inl (Finset.mem_insert_of_mem ψ.2))).2 k₁ le_rfl _ (hf ψ)).trans (by rw [Nat.cast_mul, mul_assoc]; gcongr))
        (pairIdentity ψ)).trans (by simpa using b1Impl)) fun s₂ _ h₂ => (PostCarrier.cardInProof_36 (ι := Ψ → Fin A) (n := 1) (b := (d * A * g : ℕ) * (η + 1) / A' + 0)
      (fun a => valuationSubringInProof_4 (C.𝒯 3) (totalDegreeEqAeval (C.θ 3) c₀ y) G.M Ψ (val pt) (ex a)) (by positivity) (fun p b => ?_) fun a s ne h => ?_).mono
      (fun _ => id) (by simpa using (by omega : A ^ Ψ.card ≤ B)) (by simpa using b2Impl)).mono (fun _ => id) le_rfl ?_
  · obtain ⟨b, nb⟩ := h₂ p b
    obtain ⟨b, nd⟩ := h₁ p b
    obtain ⟨pp, O, vp, mem, supportLeLog⟩ := hQ p b
    have wp := (comapIffValuation_6 (algebraMap k₁ ℂ) O (p : k₁)).2 (by simpa using vp)
    obtain ⟨π, -, isUnitInProof_122, valuationBound, primrecSucc⟩ := valuationIdentity_2 _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
    choose j hj using fun ψ => primrecSucc (f ψ) (by
      have := (O.valuation_le_one_iff _).2 (aMemO.1 (subringIffIsIntegralElem.2 ⟨q, hq.1, rtImpl ⟨ψ, (hF _).2 (.inl (Finset.mem_insert_of_mem ψ.2))⟩⟩) O
        (Option.forall.2 ⟨SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow O z.1, mem⟩))
      rwa [map_mul, valuationEqOne_16 O vp pp fun h => nd (h.mul_right _), one_mul, O.valuation_le_one_iff, ← hf] at this) (pairIdentity ψ)
    refine ⟨fun ψ => ⟨j ψ, not_le.1 fun c => nb ⟨ψ, pairIdentity ψ, pp, _, π, wp, isUnitInProof_122, (hj ψ).trans_le (pow_le_pow_right_of_le_one' isUnitInProof_122.le c)⟩⟩,
      pp, O, π, vp, valuationEqOne_16 O vp pp fun h => nd (h.mul_left _), (comapIffValuation_6 _ O π).1 isUnitInProof_122, mem, fun T h => (finrankLeDegree _ O
        ⟨_, prod_mem fun c _ => l₁ (l₀ (hinImpl.2.2.2 c c₀))⟩ π).1 (valuationBound _ ((comapIffValuation_6 _ O _).2 (supportLeLog T h))), fun ψ h => ?_⟩
    have := hj ⟨ψ, h⟩
    rw [← map_pow, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, map_pow, map_pow] at this
    simp only [ex, dif_pos h]
    exact (congrArg _ (hf ⟨ψ, h⟩).symm).trans this
  · obtain ⟨t, mapDomainEqDegree⟩ := tow (ex a)
    have := hc₁ t mapDomainEqDegree.2.1
    exact (hclImpl t _ mapDomainEqDegree y k₁ η U N₀ v s pt g _ A A' B hinImpl.1 hValuePos_3 sumBound hpr n0 hp (fun ψ h => ⟨h0 ψ h, by simp only [ex, dif_pos h]; exact (a _).2⟩)
      hb (Nat.mul_le_mul_right A r₁) A1 (by omega) ne h).mono (fun _ h => h.mono hValuePos_3 le_rfl (by omega)) le_rfl le_rfl
  · have : ((M * G.M + 1 : ℕ) : ℝ) ≤ B := Nat.cast_le.2 (by omega)
    rw [Nat.cast_succ] at this
    linarith
end

end PureShimura.H.U
