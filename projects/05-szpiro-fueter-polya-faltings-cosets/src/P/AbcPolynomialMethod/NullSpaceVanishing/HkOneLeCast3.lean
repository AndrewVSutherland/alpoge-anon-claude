import P.AbcPolynomialMethod.NullSpaceVanishing.CardMvPoCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.IteratedPreimage

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.SizedImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
open ContainsSpecialLinearNumberField

variable [CardNatAbsCondition]

section depInProof_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem supIdentity_3 {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n} {x : ℝ} :
    supIdentity (κ := κ) (φ := φ) (s := s) p n Q ∈ submoduleDep p (subgroupInProof_11 ι κ φ n s) _ 1 x ↔ Q ∈ submoduleDep p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = subgroupInProof_11 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupport.2 fun a ha => ?_, fun hQ => SigDepTheory.renameMemSubmoduleDep h (ω := 1) hQ⟩
  have inj : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : subgroupInProof ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n v).1.2 = (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupport.1 hQ (Finsupp.mapDomain (elimInrSubgroup n) a) (by
    rw [supIdentity, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDepTheory.finsuppIdentity_5 h 1 a).symm.trans_le this

theorem memFilterMemUnivLe {i j : Fin s} (h : j ≤ i) (l : subgroupInProof ι κ φ s) : valuationLtOne_2 (subgroupInProof_10 κ j) l ≤ valuationLtOne_2 (subgroupInProof_10 κ i) l := by
  have sub : l ∈ subgroupInProof_10 (ι := ι) (φ := φ) κ j → l ∈ subgroupInProof_10 (ι := ι) (φ := φ) κ i := by
    simp only [subgroupInProof_10, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valuationLtOne_2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem submoduleSubfieldBound_2 {N : ℝ} {y : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ} (x : CardZModCondition ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y (subgroupElim κ n x j) ≤ submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y (subgroupElim_3 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [subgroupElim_3, dif_pos j.2, submoduleSubfieldIdentity_2]
    exact le_sup_right
  | succ i _ ih =>
    rw [subgroupElim_3]
    split_ifs
    · rw [submoduleSubfieldIdentity_2]
      exact le_sup_of_le_left ih
    · exact ih
end depInProof_151

theorem ContainsSpecialLinearNumberField.tensorProductMemAdjoin {K σ A : Type} [Field K] [CommRing A] [Algebra K A] (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

theorem hkOneLeCast : ArithmeticConstantTupleCondition := by
  intro h1f mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6 ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 hAddLeL z ρ u g τ γ x p _ N y' hA hρ hu _ hN _ hy
  have dvdRflAlg := hAddLeL.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := intermediateFieldPos (s := s) hk
  have hNBound_7 : 3 ≤ intermediateFieldInProof_2 k s * N := hAddLeL.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have inlInr : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : mvPolynomialGt k = k * k + k := by rw [mvPolynomialGt]; ring
  have hkkImpl : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨logDetGt, derivationAddSubmonoid⟩ := mulNegOfNegOfPos_2 ι κ φ n s k ρ u p ofNatCond hρ hu
  obtain ⟨r, hr⟩ : ∃ r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n),
    r = fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n,
    U = fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := mulNegOfNegOfPos_4 h1f ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hρ hy
  have hπ := mulNegOfNegOfPos_5 h1f ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hu hy
  have hcp := mulNegOfNegOfPos_6 h1f ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u p N y' hy
  have hCutEqMin := mulNegOfNegOfPos_3 ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg g τ γ x p N hA hN
  rw [← hr] at derivationAddSubmonoid hY ⊢
  rw [← hU]
  have hm : ∀ j, (maxInProof_6 k s (j + 1) N : ℝ) ≤ mvPolynomialBound k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (valuePos_24 hk j) inlInr).le
  have hprodImpl : ∀ (j : ℕ) (P : Fin (maxInProof_6 k s (j + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n),
      (∀ a, P a ∈ submoduleSubfield_8 p n k r τ γ U j) →
      ∏ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a) ∈ submoduleDep p (subgroupInProof_11 ι κ φ n s) _ 1 (N / 4) := fun j P hP => by
    rw [← map_prod, supIdentity_3]
    refine depBound_3 ?_ (powLeDep (infLeLeftNullLe j) _ (prodMemPow hP))
    have h1 := mul_le_mul_of_nonneg_right (mulBoundInProof_25 (s := s) hk (j + 1)) inlInr.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ mvPolynomialGt k by linarith) (by linarith) (mul_pos (valuePos_24 hk j) inlInr).le
    linarith
  have hI : submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k r ≤ submoduleDep p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine ContainsSpecialLinearNumberField.tensorProductMemAdjoin (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) r) fun a ha => depBound_3 ?_ (supIdentity_3.1 (derivationAddSubmonoid a))
    exact mul_le_mul_of_nonneg_left (depIffSupport.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (maxInProof_6 k s (i + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n, (∀ a, P a ∈ submoduleSubfield_8 p n k r τ γ U i) →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s), R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ submoduleDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        (∏ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y' (subgroupElim κ n x i) from
    fun i P hP R h1 h2 => submoduleSubfieldIffDep.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hR2Impl
  subst hij
  have hs : 0 < s := i.pos
  have hNeInProof_2 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) inlInr.le
  have hValuePos_28 := mul_le_mul_of_nonneg_right (sqrtBound_5 hk hs i.2.le) inlInr.le
  have hqm : mvPolynomialGt k * maxInProof_6 k s (i + 1) N + intermediateFieldIoc_2 k s (i + 1) * N ≤ intermediateFieldIoc_2 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (valuePos_40 hk).le
    rw [addIdentity_93 i.2]
    linarith
  have hOT : (∏ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDep_5 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N :=
    SigDepTheory.qMemSubmoduleDep_3 (mulMemDep (hprodImpl i P hP) hR2Impl) (by linarith)
  refine qMemSubmoduleSubfield_2 (submoduleSubfieldIffDep.2 ⟨hOT, hCutEqMin i _ P (hm i) (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, hplImpl, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hplImpl
  obtain ⟨hDLeG, submonoidInProof⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have matrixInProof_61 : g i f ≤ k := hDLeG ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hOneLeCastIdentity : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 submonoidInProof
  have hCastLeIdentity : (g i f : ℝ) ≤ k := Nat.cast_le.2 matrixInProof_61
  show _ ∈ submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y' (((subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i) ⊓ natAddZeta κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (x.2.2.1 i f) + intermediateFieldInProof_2 k s)))
  rw [submoduleSubfieldIdentity_2, submoduleSubfieldIdentity_2, submoduleSubfieldIdentity_2, hDLeG]
  obtain ⟨Z₀, dependsOnInProof_13⟩ : ∃ Z₀, Z₀ = submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y' (subgroupElim_3 κ n x i) ⊔ submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y' (singleIdentityLeD κ n i) ⊔
    submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y' (natAddZeta κ n) ⊔ submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i f) + intermediateFieldInProof_2 k s))) := ⟨_, rfl⟩
  have aevalIdentityAeval : submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y' (subgroupElim_3 κ n x i) ≤ Z₀ :=
    dependsOnInProof_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hLeSupOfLeLeftIdentity_2 : submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y' (singleIdentityLeD κ n i) ≤ Z₀ := dependsOnInProof_13 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hLeSupOfLeLeftIdentity : submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y' (natAddZeta κ n) ≤ Z₀ := dependsOnInProof_13 ▸ le_sup_of_le_left le_sup_right
  have valueNonpos : submoduleSubfield p (subgroupInProof_11 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (maxIntermediateField k s (i + 1) (g i f) + intermediateFieldInProof_2 k s))) ≤ Z₀ := dependsOnInProof_13 ▸ le_sup_right
  rw [← dependsOnInProof_13]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supIdentity (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (supIdentity (κ := κ) (φ := φ) (s := s) p n).toLinearMap), fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZImpl]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * intermediateFieldInProof_2 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, maxInProof_6 k s (a + 1) N := ⟨_, rfl⟩
  have b1Impl : 3 * intermediateFieldInProof_2 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have b2Impl : (b : ℝ) ≤ 3 * intermediateFieldInProof_2 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * intermediateFieldInProof_2 k s * N by positivity)]
  have hAddEqBy : (c : ℝ) ≤ 1 + 2 * mvPolynomialBound k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (rangeLeMul hk i.2.le) inlInr.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : mvPolynomialBound k s (i + 1) * N < maxInProof_6 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := mulLeAdd_8 hk i.2
  have s2 := lamBound_18 hk i.2
  have hMulLeMulOfNonnegRightIdentity_7 := mul_le_mul_of_nonneg_right s1 inlInr.le
  have hMulLeMulOfNonnegRightIdentity_8 := mul_le_mul_of_nonneg_right s2 inlInr.le
  obtain ⟨E, hE⟩ : ∃ E, maxInProof_6 k s (i + 1) N = E + b + c := by
    have : b + c ≤ maxInProof_6 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ maxInProof_6 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨maxInProof_6 k s (i + 1) N - (b + c), by omega⟩
  have hEImpl : (maxInProof_6 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have subalgebraInProof_4 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have b0Impl : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hEImpl, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ submoduleInProof_15 p _ n k r ⊔ null p _ n k r τ γ U i) * submoduleDep p _ _ 1 k) ^
      maxInProof_6 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine powerSeriesExpand (y := k * k) ?_ hI ((nullBound_3 i).trans (depBound_3 hkkImpl)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact depBound_3 (mul_le_mul_of_nonneg_right hCastLeIdentity (by linarith)) (powMemDep (supIdentity_3.1 (logDetGt i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZImpl _).2 ?_)
      have hg : maxIntermediateField k s (i + 1) (g i f) = g i f * (mvPolynomialBound k s (i + 1) - 2 * mvPolynomialBound k s i - 4 * intermediateFieldInProof_2 k s) - 4 * intermediateFieldInProof_2 k s := by
        rw [maxIntermediateField, maxInProof_7, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ mvPolynomialBound k s (i + 1) - 2 * mvPolynomialBound k s i - 4 * intermediateFieldInProof_2 k s by linarith) hOneLeCastIdentity
        linarith
      have := submoduleSubfieldIffDep.2 (hπ i f (maxIntermediateField k s (i + 1) (g i f)) (g i f * E) _ _ (le_max_left _ _) (by
        have h1 : (mvPolynomialBound k s (i + 1) - 2 * mvPolynomialBound k s i - 4 * intermediateFieldInProof_2 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mulMemDep (supIdentity_3.2 hC) hR2Impl) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCastLeIdentity subalgebraInProof_4) (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [submoduleSubfieldIdentity_2] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hLeSupOfLeLeftIdentity_2 valueNonpos this
    · rw [submoduleInProof_15, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine ContainsSpecialLinearNumberField.tensorProductMemAdjoin (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) r) (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (hZImpl _).2 ?_
      have h1 := depIffSupport_3.1 (powLeDep_2 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (depIffSupport.1 (powLeDep inf_le_right b hB) a ha) (by linarith : (0 : ℝ) ≤ k)
      have := submoduleSubfieldIffDep.2 (hY i a _ _ (by linarith) (mulMemDep (supIdentity_3.2 hC) hR2Impl) (by push_cast; linarith))
      rw [submoduleSubfieldIdentity_2] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hLeSupOfLeLeftIdentity_2 hLeSupOfLeLeftIdentity this
    · rw [hc]
      refine nullLeZ (fun a => maxInProof_6 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine powLeZ (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (hZImpl _).2 ?_) ha
      have hC' : C ∈ submoduleDep p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine depBound_3 ?_ hC
        have := mul_le_mul_of_nonneg_left hkkImpl c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (mulMemDep (hprodImpl j P' hP') hR2Impl) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (supIdentity p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J hJImpl => ?_)).1 (hLeSupOfLeLeftIdentity_2 (submoduleSubfieldIffDep.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine aevalIdentityAeval (submoduleSubfieldBound_2 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ (⟨j, hjs⟩ : Fin s))) (intermediateFieldIoc k s (i + 1) * N) := depIffSupport.2 fun a ha =>
          (supportIdentitySumLeSumLe (memFilterMemUnivLe (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans (depIffSupport.1 hR1 a ha)
        refine depBound_3 ?_ (mulMemDep ((hS J hJImpl).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (intermediateFieldBound_4 hk (show j + 1 < i + 1 by omega) i.2) inlInr.le
        show _ ≤ intermediateFieldIoc k s (j + 1) * N
        linarith
      · refine depBound_3 ?_ (mulMemDep (hS J hJImpl).2.1 hR2Impl)
        have := mul_le_mul_of_nonneg_right (leInductionBaseLe hk (show j + 1 ≤ i from hj) i.2.le) inlInr.le
        show _ ≤ intermediateFieldIoc_2 k s (j + 1) * N
        linarith
  exact hle (prodMemPow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end Arithmetic.ConstantTuple.SizedImpl
