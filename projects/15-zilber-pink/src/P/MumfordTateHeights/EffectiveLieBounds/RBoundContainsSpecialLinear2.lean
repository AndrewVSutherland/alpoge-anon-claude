import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.MumfordTateHeights.EffectiveLieBounds.FinrankSubalgebra
import P.MixedShimuraVarieties.MixedSiegelBounds.TransApplyRingEquiv
import P.MumfordTateHeights.EffectiveLieBounds.HTZpowMem
import P.MumfordTateHeights.EffectiveLieBounds.PjTgt
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex SiegelModularVarieties
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem lieInProof_74 (l : submoduleFrame) {𝔲 : Sub r} {c : ℕ} (s : TotalDegreeCondition (detNeAlgebraMap g 𝔲) c) : ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, LowLieCondition A) → TotalDegreeCondition 𝔩 N → TotalDegreeCondition (detNeAlgebraMap g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → ∀ A ∈ detNeAlgebraMap g 𝔲, derivationInProof γ.1 * A * derivationInProof γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.extInProof_7 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.extInProof_10 g r).1 ℚ).1 _).1 ((l.extInProof_10 g r).2.2.1 γ hγ).1
    have := (((l.extInProof_10 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [SubringIsHomogeneousOneData])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← mulIdentity_12, mul_inv_cancel, show derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [bkImpl]
  obtain ⟨γ₀, h0, hc⟩ := s
  refine fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩
  have finrankEqProd := normalizerBound_3 l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (detNeAlgebraMap g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((detNeAlgebraMap g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (finrankEqProd hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (finrankEqProd hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : detNeAlgebraMap g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := detNeAlgebraMap g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end OptimalSubvarieties.ThetaGaloisOrbits
end
namespace MixedSiegelBounds.L
open Matrix Complex SiegelModularVarieties OptimalSubvarieties OptimalSubvarieties.EffectiveLieBounds
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht rtImpl MvPolynomialAevalCondition matrixInProof_2 submoduleField closedBallMembership idealSpan_2 PrimrecConstCondition)
variable {g r : ℕ}

theorem natAbsEqProd {κ : Type} [Fintype κ] [DecidableEq κ] {n N B q₀ e : ℕ} (cardFactorial_4 : ∀ (ι : Type) (A : ι → Fin n → ℤ) (b : ι → ℤ),
    (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) → (∃ x : Fin n → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : Fin n → ℤ),
      0 < q ∧ q ≤ B ∧ (∀ k, |z k| ≤ B) ∧ ∀ i, ∑ k, A i k * z k = q * b i) (submoduleMatrix : 1 ≤ N) {a : Fin n → κ → ℕ}
    (ha : ∀ i k, a i k ≤ N) {u : κ → ℂ} {k : κ} (u0 : u k ≠ 0) {realInProof_3 : ℂ} (t0 : realInProof_3 ≠ 0) (q0 : 0 < q₀) {γ : κ → ℕ}
    (hγ : ∀ k', u k' = 0 → γ k' = 0) {j j' : Fin e → Fin n} (hj : ∀ k', u k' ≠ 1 →
      ∑ l, a (j l) k' = (if k' = k then q₀ else 0) + γ k' ∧ ∑ l, a (j' l) k' = γ k') :
    ∃ (q : ℕ) (z : Fin n → ℤ), 0 < q ∧ q ≤ B ∧ (∀ i, (z i).natAbs ≤ B) ∧
      u k ^ (q : ℤ) = ∏ i, ((∏ k', u k' ^ a i k') / realInProof_3) ^ z i := by
  classical
  have q1Impl : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  have hSubmoduleMatrixIdentity_96 : (1 : ℤ) ≤ N := by exact_mod_cast submoduleMatrix
  have ne : ∀ j : Fin e → Fin n, (∀ k', u k' = 0 → ∑ l, a (j l) k' = 0) → ∀ l, ∏ k', u k' ^ a (j l) k' ≠ 0 := fun j h l =>
    Finset.prod_ne_zero_iff.2 fun k' _ z => (pow_eq_zero_iff'.1 z).2
      (Finset.sum_eq_zero_iff.1 (h k' (pow_eq_zero_iff'.1 z).1) l (Finset.mem_univ l))
  have n1 := ne j fun k' z => by
    rw [(hj k' (z ▸ zero_ne_one)).1, hγ k' z, if_neg fun x : k' = k => u0 (x ▸ z)]
  have n2Impl := ne j' fun k' z => by rw [(hj k' (z ▸ zero_ne_one)).2, hγ k' z]
  have logLeFinrank : ∀ f : Fin n → ℝ, ∑ i, f i * ((∑ l, ((if j l = i then (1 : ℝ) else 0) - if j' l = i then 1 else 0)) / q₀) =
      (∑ l, f (j l) - ∑ l, f (j' l)) / q₀ := fun f => by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_sub]
  obtain ⟨q, z, a1, a2, a3, a4Impl⟩ := cardFactorial_4 (Fin n ⊕ Option κ)
    (Sum.elim (fun i i' => if i' = i ∧ ∏ k', u k' ^ a i k' = 0 then 1 else 0)
      fun o i => o.elim 1 fun k' => if u k' = 1 then 0 else a i k')
    (Sum.elim 0 fun o => o.elim 0 fun k' => if u k' ≠ 1 ∧ k' = k then 1 else 0) (by
      rintro (i | _ | k')
      · exact ⟨by simp, fun i' => by simp only [Sum.elim_inl]; split_ifs <;> simp [submoduleMatrix]⟩
      · exact ⟨by simp, fun i' => by simp [submoduleMatrix]⟩
      · exact ⟨by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [submoduleMatrix],
          fun i' => by simp only [Sum.elim_inr, Option.elim]; split_ifs <;> simp [ha]⟩) ⟨_, fun x => (logLeFinrank _).trans (by
      rcases x with i | _ | k'
      · have m1 : ∀ l, ¬ (j l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => n1 l (y.1 ▸ y.2)
        have prodEqMul : ∀ l, ¬ (j' l = i ∧ ∏ k', u k' ^ a i k' = 0) := fun l y => n2Impl l (y.1 ▸ y.2)
        simp [m1, prodEqMul]
      · simp
      · by_cases y : u k' = 1
        · simp [y]
        · simp only [Sum.elim_inr, Option.elim, if_neg y, Int.cast_natCast, ← Nat.cast_sum, (hj k' y).1, (hj k' y).2]
          by_cases w : k' = k
          · simp [w, q1Impl, w ▸ y]
          · simp [w])⟩
  clear cardFactorial_4 logLeFinrank ne n1 n2Impl hj hγ
  refine ⟨q, z, a1, a2, fun i => by have := abs_le.1 (a3 i); omega, ?_⟩
  have z0 : ∀ i, ∏ k', u k' ^ a i k' = 0 → z i = 0 := fun i y => by simpa [y] using a4Impl (.inl i)
  have z1Impl : ∑ i, z i = 0 := by simpa using a4Impl (.inr none)
  simp only [div_zpow, Finset.prod_div_distrib, sumEqProd_6 t0, z1Impl, zpow_zero, div_one, ← Finset.prod_zpow, ← zpow_natCast,
    ← _root_.zpow_mul]
  rw [Finset.prod_comm, ← Finset.prod_ite_eq_of_mem' Finset.univ k (fun _ => u k ^ (q : ℤ)) (Finset.mem_univ k)]
  refine Finset.prod_congr rfl fun k' _ => ?_
  by_cases y : u k' = 1
  · split_ifs with w
    · rw [← w, y]; simp
    · simp [y]
  by_cases y0Impl : u k' = 0
  · rw [if_neg fun x : k' = k => u0 (x ▸ y0Impl)]
    refine (Finset.prod_eq_one fun i _ => ?_).symm
    rcases Nat.eq_zero_or_pos (a i k') with v | v
    · simp [v]
    · rw [z0 i (Finset.prod_eq_zero (Finset.mem_univ k') (by rw [y0Impl, zero_pow v.ne'])), mul_zero, zpow_zero]
  have := a4Impl (.inr (some k'))
  simp only [Sum.elim_inr, Option.elim, ne_eq, y, if_false, not_false_eq_true, true_and] at this
  rw [sumEqProd_6 y0Impl, this]
  split_ifs with w
  · rw [w, mul_one]
  · simp

theorem existsSingleInlIdentity {M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {s : Finset (PrimrecConstCondition r)} (hs : Function.Bijective fun (S : 𝔲) (m : s) => idealSpan_2 S.1 m.1)
    (c : Ox r → toLexInProof g M) (k : elimAddCases g r M) : ∃ (q₀ : ℕ) (β β' : elimAddCases g r M →₀ ℕ), 0 < q₀ ∧ DegreeSumCondition 𝔲 β β' ∧ ∀ k', k' ≠ (none, c none) →
      (∀ m ∈ s, k' ≠ (some m, c (some m))) → β k' = (if k' = k then q₀ else 0) ∧ β' k' = 0 := by
  choose e he using fun m : s => hs.2 (Pi.single m 1)
  obtain ⟨q, q0, n, hn⟩ := existsDenDetIff (of fun (m : s) (_ : Unit) => inlIdentity k.1 ⬝ᵥ (e m).1 *ᵥ inlIdentity k.1)
  have sp : ∀ m, ((n m ()).toNat : ℚ) = (-n m ()).toNat + q * (inlIdentity k.1 ⬝ᵥ (e m).1 *ᵥ inlIdentity k.1) := fun m => by
    have a : ((n m () : ℤ) : ℚ) = q * (inlIdentity k.1 ⬝ᵥ (e m).1 *ᵥ inlIdentity k.1) := congrFun (congrFun hn m) ()
    rw [← a]
    exact_mod_cast (by omega : ((n m ()).toNat : ℤ) = (-n m ()).toNat + n m ())
  refine ⟨q, .single k q + ∑ m : s, .single (some m.1, c (some m.1)) (-n m ()).toNat +
    .single (none, c none) (∑ m : s, (n m ()).toNat), ∑ m : s, .single (some m.1, c (some m.1)) (n m ()).toNat +
    .single (none, c none) (q + ∑ m : s, (-n m ()).toNat), q0, ⟨?_, fun S hS => ?_⟩, fun k' x y => ?_⟩
  · simp only [map_add, map_sum, Finsupp.degree_single]; ring
  · let φ : (elimAddCases g r M →₀ ℕ) →+ ℚ := Finsupp.liftAddHom fun k =>
      (AddMonoidHom.mulRight (inlIdentity k.1 ⬝ᵥ S *ᵥ inlIdentity k.1)).comp (Nat.castAddMonoidHom ℚ)
    have p : ∀ k a, φ (.single k a) = a * (inlIdentity k.1 ⬝ᵥ S *ᵥ inlIdentity k.1) := fun k a => Finsupp.liftAddHom_apply_single ..
    have lin : ∀ v : Fin r → ℚ, v ⬝ᵥ (∑ m : s, idealSpan_2 S m.1 • e m).1 *ᵥ v = ∑ m : s, idealSpan_2 S m.1 * (v ⬝ᵥ (e m).1 *ᵥ v) :=
      fun v => by simp [sum_mulVec, dotProduct_sum, smul_mulVec]
    have eeImpl : (⟨S, hS⟩ : 𝔲) = ∑ m : s, idealSpan_2 S m.1 • e m := hs.1 (funext fun m => ((lin _).trans
      ((Finset.sum_congr rfl fun a _ => congrArg (idealSpan_2 S a.1 * ·) (congrFun (he a) m)).trans (by simp [Pi.single_apply]))).symm)
    rw [← eeImpl] at lin
    change φ _ = φ _
    simp only [map_add, map_sum, p, sp, add_mul, Finset.sum_add_distrib, show (inlIdentity none : Fin r → ℚ) = 0 from rfl,
      zero_dotProduct, mul_zero, add_zero]
    rw [lin (inlIdentity k.1), add_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => (congrArg _ (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
  · have y' : ∀ m : s, k' ≠ (some m.1, c (some m.1)) := fun m => y m.1 m.2
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.single_eq_of_ne x, Finsupp.single_eq_of_ne (y' _),
      Finset.sum_const_zero, add_zero, and_true]
    simp [Finsupp.single_apply, eq_comm]

theorem finiteDimensionalLeFinrank_7 (k : snocLast) [FiniteDimensional ℚ k] {ι : Type} [Fintype ι] {x : ι → ℂ} {B : ℕ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ x i ^ (q : ℤ) ∈ k) : ∃ K : snocLast, FiniteDimensional ℚ K ∧ k ≤ K ∧
      Module.finrank ℚ K ≤ Module.finrank ℚ k * B ^ Fintype.card ι ∧ ∀ i, x i ∈ K := by
  classical
  choose q q0 powIdentityMembership m using h
  choose S c idealMvPowerSeries_4 using fun i => aevalIdentity_13 (Int.natCast_ne_zero.2 (q0 i).ne') (x i ^ (q i : ℤ))
  obtain ⟨K, a, b, d, e⟩ := pairEqBase k ι x (Fintype.piFinset S) fun σ hσ =>
    Fintype.mem_piFinset.2 fun i => idealMvPowerSeries_4 i _ (by rw [← map_zpow₀, hσ _ (m i)])
  refine ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ ?_), e⟩
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => (c i).trans (powIdentityMembership i)
theorem cardMembership_7 (h0 : submoduleField) (k : snocLast) [NumberField k] {ι : Type} (s : Finset ι) {x : ι → ℂ} (h : ∀ i, x i ∈ k) :
    aevalIdentity_26 (∏ i ∈ s, x i) ≤ ∑ i ∈ s, aevalIdentity_26 (x i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (aevalIdentityEqNatAbs h0 k (one_mem k) 0).le
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (monoLeRfl_2 h0 k (h a) (prod_mem fun i _ => h i)).trans (add_le_add_right ih _)

theorem rBoundContainsSpecialLinear (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (X : ThetaValueBounds.Ext) (h0 : submoduleField) (idealIdentity : SubringSubCondition_2)
    (lc : ∀ g M, subringInProof 7 g M → ∀ r R, repEqTop g r M R → ∀ (T : Pt (g + r)) (k : snocLast) [NumberField k] y, MvPolynomialAevalCondition M T k y →
      ∃ N : ℕ, TotalDegreeCondition (closedBallMembership ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ SiegelOptimalBounds.E 40 R) : SubringConditionAevalIdentity_2 := by
  classical
  intro g M lv r 𝔲 D R ⟨finiteTypeEqSpec, hn, hα, sp⟩
  have hM : M ≤ R := (SiegelOptimalBounds.rBound 95 M).trans finiteTypeEqSpec.1
  have hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R := le_trans (Nat.le_add_left _ g) ((SiegelOptimalBounds.rBound 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans finiteTypeEqSpec.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans finiteTypeEqSpec.2
  have R1Impl : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, natDegreeEqQ⟩ := ThetaGaloisOrbits.isAlgebraicLeN G l b
    (idealIdentity g M ⟨lv.1, (Nat.factorial_dvd_factorial (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, cardFactorial_4⟩ := PolynomialBounds.elimCard_7 (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R finiteTypeEqSpec
  have hAckBound := le_refl R
  have cardFactorial_2 := le_refl (SiegelOptimalBounds.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, eCImpl⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (elimAddCases g r M)) +
    Fintype.card (elimAddCases g r M × elimAddCases g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, toAffinePoint, hc⟩ := ((((ElimInlCondition_2.const C).mul ElimInlCondition_2.idImpl).pow (SiegelOptimalBounds.E 40 R)).add (ElimInlCondition_2.const R)).matrixAckMembership (c' := SiegelOptimalBounds.E 45 R) (by
    rw [← eCImpl, ← eB]; exact (SiegelOptimalBounds.polynomialIdentity_2 (k := 44) hR (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12))))
  have M0 := lv.1
  generalize SiegelOptimalBounds.E 40 R = c₁ at lc hc
  generalize SiegelOptimalBounds.E 45 R = c₂ at toAffinePoint
  clear cardFactorial_2 be hR finiteTypeEqSpec lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, subgroupInProof, ⟨s, cc, hs, x0, x1⟩, -⟩ := natDegreeEqQ p pm
  clear natDegreeEqQ
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T subgroupInProof.1)
  have t0 := (valueNonneg_2 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : elimAddCases g r M → ℂ, ∀ k, OptimalSubvarieties.co M T k = OptimalSubvarieties.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, OptimalSubvarieties.co M T k = OptimalSubvarieties.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have polynomialMvPolynomial : ∀ i, OptimalSubvarieties.optionEquivLeftEqZero D.α (OptimalSubvarieties.co M T) i = OptimalSubvarieties.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [OptimalSubvarieties.optionEquivLeftEqZero, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, distLeAdd.θ, ← EffectiveLieBounds.mulDivMulLeftEq ((D.sep p pm T subgroupInProof.1).2 ⟨1, one_mem _, T, subgroupInProof, (OptimalSubvarieties.arithmeticActionEqEval T).symm⟩), rtImpl, polynomialMvPolynomial, polynomialMvPolynomial,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ aevalIdentity_26 (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := aevalIdentityEqHeight h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, prodEqZero, hβ⟩ := existsSingleInlIdentity hs cc j
    obtain ⟨γ, f, g0Impl, hf⟩ := D.gen T subgroupInProof.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, prodEqZero⟩, ⟨prodEqZero.1.symm, fun S x => (prodEqZero.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, a4Impl⟩ := natAbsEqProd (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (cardFactorial_4 ι R A a x).2) R1Impl
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (polynomialMvPolynomial i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => g0Impl k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at a4Impl
    refine ⟨q, a1, a2, a4Impl ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [a4Impl]
    refine (cardMembership_7 h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [aevalIdentityEqNatAbs h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((aevalIdentityBound_3 h0 y _).trans hh) (aevalIdentityNonneg_2 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, addSubmonoidInProof_2, toAffinePoint_10⟩ := finiteDimensionalLeFinrank_7 k (x := fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (GaloisOrbitLemmas.CardBallCondition.zModEqOne_5 M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := existsNumberFieldFinrank K
  have hU : ∀ j, aevalIdentity_26 (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (natAbsInProof_3 h0 K (toAffinePoint_10 (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (toAffinePoint_10 (some _)) (zpow_mem (toAffinePoint_10 (some _)) _)⟩)
    ⟨subgroupInProof.1, toAffinePoint_10 none, fun i => by rw [rtImpl, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, ThetaGaloisOrbits.mulVecIdentity l D pm subgroupInProof (ThetaGaloisOrbits.lieInProof_74 l (subringEqSupport ((toSubmoduleInProof_4 X D.symm).2 R sp)) _ N
    (ThetaGaloisOrbits.lieBound l ThetaGaloisOrbits.subInProof_68 subgroupInProof.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (valueNonneg_2 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) toAffinePoint))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast addSubmonoidInProof_2.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (elimAddCases g r M × elimAddCases g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have a4Impl := Finset.sum_le_card_nsmul Finset.univ (fun i : elimAddCases g r M × elimAddCases g r M => aevalIdentity_26 (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (monoLeRfl_2 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (toAffinePoint_10 (some _))
      (zpow_mem (toAffinePoint_10 (some _)) _)).trans (by
      have := aevalIdentityEqNatAbs h0 K (x := u i.2) (toAffinePoint_10 (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at a4Impl
  rw [logIdentity_2 h0]
  have ackBound_2 := a4Impl.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 ackBound_2
  change _ + ∑ i : elimAddCases g r M × elimAddCases g r M, aevalIdentity_26 (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end MixedSiegelBounds.L
