import P.PureShimuraVarieties.AdelicGaloisAction.VecMulVecPadicInt
import P.PureShimuraVarieties.AdelicGaloisAction.EvalEqZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
import P.PureShimuraVarieties.AdelicGaloisAction.ExistsIso
import P.SiegelThetaBounds.IntegralClosureBounds.BinaryPolynomial

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.FlipClosedCondition.K
open Matrix Polynomial PureShimura.L
open Lie (colIdentity IsUnitCondition)
open NormedSpace (exp)
open PadicPlaces (addSubmonoidInProof intermediateFieldMatrix evalEqFderivGt ev)
open SpecialPointFrobenius (submoduleMatrix_2 One)
open PureShimura.AdelicGaloisAction (expSym_2 isSymmInProof expSym_5 expSym_3 expSym_4)
variable {n p : ℕ} [f : Fact p.Prime]

theorem trdegCentre : PrimeAddSubmonoidCondition := fun n p _ j a h => by
  choose A hA using h
  obtain rfl : a = 1 + (2 * p : ℤ_[p]) • of A := Matrix.ext fun i i' => eq_add_of_sub_eq' (hA i i')
  exact detNePow (j.comp PadicInt.Coe.ringHom) (j.injective.comp Subtype.val_injective) _
theorem aevalNeElim : UltrafilterDerivationCondition := fun n p _ j 𝒮 Q h => by
  letI := j.toAlgebra
  obtain ⟨τ, β, s, F, i, rfl⟩ := mulEqSubring ℚ_[p] Q
  have e : ∀ a, polynomialEqMvPolynomial (∑ b ∈ s, β b • (F b).map (algebraMap ℚ_[p] ℂ)) (monotoneAffineHeight j a) = ∑ b ∈ s, ev (.id _) (F b) (evalEqFderivGt a) • β b := fun a =>
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => (MvPolynomial.smul_eval _ _ _).trans ((mul_comm _ _).trans
      (congrArg (· * _) ((MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp_left j (.id _) _ _).symm))))
  replace h := fun a m => linearIndependent_iff'.1 i s _ ((e a).symm.trans (h a m))
  refine ⟨fun a k => (e a).trans (Finset.sum_eq_zero fun b m => smul_eq_zero_of_left ?_ _), fun Θ k t => (map_sum _ _ _).trans
    (Finset.sum_eq_zero fun b m => (MvPolynomial.smul_eval _ _ _).trans (mul_eq_zero_of_right _ (evalEqZero_19 _ Θ (fun N =>
      by rw [MvPolynomial.eval₂_map]; exact k _ (fun a l => h a l b m) N) t)))⟩
  choose c c1 c2 using k
  exact tendsto_nhds_unique (tendstoGtEval_2 (F b) a c c2) (tendsto_const_nhds.congr fun l => (h _ (c1 l) b m).symm)
theorem algebraMapIffIntegralClosure (matrixInProof_30 : SiegelModularVarieties.IntegralClosureBounds.PtsMatrixCondition) : MvPolynomialIdealCondition_4 := fun n Φ 𝔞 c h k => by
  obtain ⟨ψ, e⟩ := matrixInProof_30 _ _ ℂ ((Ideal.Quotient.mk 𝔞).comp (MvPolynomial.aeval (R := ℂ) Φ).toRingHom) (MvPolynomial.eval c)
    ((mvPolynomialAeval_40 Φ fun j => ⟨_, h j⟩).trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
    fun F m => k F (Ideal.Quotient.eq_zero_iff_mem.1 m)
  have : MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk 𝔞 (.X i))) = ψ.comp (Ideal.Quotient.mk 𝔞) := MvPolynomial.ringHom_ext
    (fun a => by simpa using (DFunLike.congr_fun e (.C a)).symm) (by simp)
  exact ⟨_, fun g m => by rw [this, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero],
    fun s => by simpa [this] using DFunLike.congr_fun e (.X s)⟩

abbrev isHomogeneousDvdCastRingHom (p : ℕ) [Fact p.Prime] : FlipCondition n ℤ →+* FlipCondition n ℤ_[p] := (Int.castRingHom _).mapMatrix
abbrev minpolyIdentity (m : ℕ) : FlipCondition n ℤ_[p] →+* FlipCondition n (ZMod (p ^ m)) := (PadicInt.toZModPow m).mapMatrix
abbrev algebraMapEqSingle (N : ℕ) : FlipCondition n ℤ →+* FlipCondition n (ZMod N) := (Int.castRingHom _).mapMatrix
theorem powIffMinpolyIdentity_2 {m : ℕ} {a b : FlipCondition n ℤ_[p]} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - b i i') ↔ minpolyIdentity m a = minpolyIdentity m b :=
  (forall₂_congr fun _ _ => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]; rfl).trans
    Matrix.ext_iff
theorem minpolyIdentityIdentity_18 (m : ℕ) (A : FlipCondition n ℤ) : minpolyIdentity m (isHomogeneousDvdCastRingHom p A) = algebraMapEqSingle _ A := Matrix.ext fun _ _ => map_intCast (PadicInt.toZModPow m) _
theorem powIffMinpolyIdentity {m : ℕ} {a : FlipCondition n ℤ_[p]} {A : FlipCondition n ℤ} : (∀ i i', (p : ℤ_[p]) ^ m ∣ a i i' - A i i') ↔ minpolyIdentity m a = algebraMapEqSingle _ A :=
  (powIffMinpolyIdentity_2 (b := isHomogeneousDvdCastRingHom p A)).trans (by rw [minpolyIdentityIdentity_18])
theorem aEqB_158 {a b : FlipCondition n ℤ_[p]} (h : ∀ m, minpolyIdentity m a = minpolyIdentity m b) : a = b :=
  Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun m => congrFun₂ (h m) i j
theorem addBound_87 (u : ℕ → FlipCondition n ℤ) (h : ∀ m, expSym (p ^ m) (u m) (u (m + 1))) : ∃ a : FlipCondition n ℤ_[p], ∀ m, minpolyIdentity m a = algebraMapEqSingle _ (u m) :=
  (tendstoDivisibility u fun m i i' => by exact_mod_cast isSymmInProof (h m) i i').imp fun _ k m => powIffMinpolyIdentity.1 (k m)
theorem existsIsAlgebraic_5 {L : LieLattice n} {a : FlipCondition n ℤ_[p]} {u : ℕ → FlipCondition n ℤ} (h : ∀ m, minpolyIdentity m a = algebraMapEqSingle _ (u m)) {v} (i : expSym (p ^ 1) (v * u 1) 1)
    (k : ∀ m x, expSym (p ^ m) (u m * ad L ℤ x) (ad L ℤ (u m *ᵥ x) * u m)) : IsUnitCondition L a := by
  refine ⟨(isUnit_iff_isUnit_det a).2 (by_contra fun z => ?_), fun x => aEqB_158 fun m => ?_⟩
  · have : Fact (1 < p ^ 1) := ⟨(pow_one p).symm ▸ f.1.one_lt⟩
    have e := congrArg det ((map_mul (algebraMapEqSingle _) _ _).symm.trans ((AdelicGaloisAction.expSymIffCastRingHom.1 i).trans (map_one (algebraMapEqSingle _))))
    rw [det_mul, ← h, ← RingHom.map_det _ a, show PadicInt.toZModPow 1 a.det = 0 from (PadicInt.ker_toZModPow 1).ge (by
      rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p]), mul_zero, det_one] at e
    exact zero_ne_one e
  choose z hz using fun i => ZMod.intCast_surjective (PadicInt.toZModPow m (x i))
  have e : ∀ (x : MatrixMvPolynomialCondition n ℤ_[p]) (z : MatrixMvPolynomialCondition n ℤ), (∀ i, (z i : ZMod (p ^ m)) = PadicInt.toZModPow m (x i)) →
      minpolyIdentity m (ad L _ x) = algebraMapEqSingle _ (ad L ℤ z) := fun x z h => Matrix.ext fun _ _ => by simp [ad, Matrix.sum_apply, h, -zsmul_eq_mul]
  rw [map_mul, map_mul, e x z hz, e _ (u m *ᵥ z) fun i => by
    simp [mulVec, dotProduct, hz, show ∀ j, PadicInt.toZModPow m (a i j) = u m i j from congrFun₂ (h m) i], h, ← map_mul, ← map_mul]
  exact AdelicGaloisAction.expSymIffCastRingHom.1 (k m z)

theorem denseInProof_3 (charPIsLocalRing_2 : SpecialPointFrobenius.FiniteDimensionalSubmoduleMatrix) (fin : SpecialPointFrobenius.MvPolynomialEvalCondition_4) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) : SubmoduleMeasureCondition := fun D C k y l fl hk => by
  have p0 := pow_pos fl.1.pos
  choose! ρ h using fun σ (f : submoduleMatrix_2 k σ) => show ∃ a : FlipCondition D.n ℤ_[l], ∀ u, C.SrcTgtCoreConditionToRData σ y y u → ∀ m, minpolyIdentity m a = algebraMapEqSingle _ (u (l ^ m)) from
    let ⟨u, m⟩ := (univPiFinset D C k y hk).2.1 σ f
    (addBound_87 _ fun i => (C.wf _ _ _ _ m).2.2.2.1 _ _ (p0 (i + 1)) (pow_dvd_pow l i.le_succ)).imp fun _ e v m' i =>
      (e i).trans (AdelicGaloisAction.expSymIffCastRingHom.1 ((fin D C k y hk _ (p0 i)).1 σ u v m m'))
  have mul : ∀ σ τ, submoduleMatrix_2 k σ → submoduleMatrix_2 k τ → ρ (σ * τ) = ρ σ * ρ τ := fun σ τ a b => aEqB_158 fun m => by
    obtain ⟨u, c⟩ := (univPiFinset D C k y hk).2.1 σ a
    obtain ⟨v, d⟩ := (univPiFinset D C k y hk).2.1 τ b
    rw [map_mul, h σ a u c, h τ b v d, h _ ((SpecialPointFrobenius.rangeIdentity_2 k).mul_mem a b) _ (C.mul _ _ _ _ _ _ _ d c), map_mul]
  refine ⟨ρ, fun σ f => ?_, fun k' r m σ _ le tendstoGtAtTop f => ?_⟩
  · obtain ⟨u, c⟩ := (univPiFinset D C k y hk).2.1 σ f
    obtain ⟨v, -, e⟩ := C.inv _ _ _ _ c
    refine ⟨fun a => ⟨fun ⟨w, d, e⟩ => aEqB_158 fun m => (powIffMinpolyIdentity.1 (e m)).trans (h σ f w d m).symm, fun e => ⟨u, c, fun m =>
      powIffMinpolyIdentity.2 (e ▸ h σ f u c m)⟩⟩, existsIsAlgebraic_5 (h σ f u c) (e _ (p0 1)) fun m x => ((C.wf _ _ _ _ c).2.2.2.2 _ (p0 m) x).1, fun i => ?_,
      fun u c m => powIffMinpolyIdentity.2 (h σ f u c m)⟩
    induction i with
    | zero => exact aEqB_158 fun m => (h 1 (fun _ _ => rfl) _ ((C.one y hk.1 _ _).2 ⟨1, one_mem _,
        ((congrArg (· *ᵥ y) (idealIdentityEqOne (R := ℝ))).trans (one_mulVec y)).symm, fun _ _ => expSym_3⟩) m).trans ((map_one _).trans (map_one _).symm)
    | succ i e => rw [pow_succ, mul _ _ ((SpecialPointFrobenius.rangeIdentity_2 k).pow_mem f i) f, e, pow_succ]
  obtain ⟨-, E, _, e⟩ := fin D C k y hk _ (p0 m)
  obtain ⟨q, v, a, b, c⟩ := charPIsLocalRing_2 k' (k' ⊔ E) σ r inferInstance le_sup_left f tendstoGtAtTop
  have g : submoduleMatrix_2 (k' ⊔ E) (σ⁻¹ * v.σ) := fun z h => σ.symm_apply_eq.2 (c z h)
  have g' : submoduleMatrix_2 k (σ⁻¹ * v.σ) := fun z h => g z ((le.trans le_sup_left) h)
  obtain ⟨u, d⟩ := (univPiFinset D C k y hk).2.1 _ g'
  refine ⟨q, v, a, b, powIffMinpolyIdentity_2.2 ?_⟩
  rw [← mul_inv_cancel_left σ v.σ, mul _ _ (fun z h => f z (le h)) g', map_mul, h _ g' u d,
    show algebraMapEqSingle _ (u _) = 1 from (AdelicGaloisAction.expSymIffCastRingHom.1 (e _ u (fun z h => g z (le_sup_right (a := k') h)) d)).trans (map_one (algebraMapEqSingle _)), mul_one]

theorem canonicalHeights_5 : SubgroupZModSubalgebraCondition_3 := fun univPiFinset auImpl fin valuationLtOne oneLtValuation inr S prodEqZero D selImpl r₀ fr r2 y k smImpl hk => by
  obtain ⟨c, c', ζ, c0, z, prodEqZero⟩ := prodEqZero D selImpl r₀ r2
  obtain ⟨N, inlInr_2, g⟩ := (valuationLtOne D _).1 k y hk
  obtain ⟨-, E, _, hE⟩ := fin D _ k y hk r₀ fr.1.pos
  have := hk.2.1
  have := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have lv : ∀ γ ∈ D.subMembership 3, idealIdentity ℂ γ ∈ submonoidInProof_4 D.L := fun γ m => by
    obtain ⟨ι⟩ := PureShimura.E.ContinuousMapMemZmultiplesOfPrimeTheory.exists_iso (p := 3)
    obtain ⟨a, b⟩ := ((canonicalHeights D 3).1 γ).1 m
    refine inr D _ ⟨.of_mul_eq_one _ (idealIdentityIdentity γ).1, idealIdentityIdentity_3 a⟩ ((congrArg CharZeroModelCondition_2 (Matrix.ext fun _ _ => map_intCast
      ((ι.symm.toRingHom.comp (algebraMap ℚ_[3] _)).comp PadicInt.Coe.ringHom) _)).mp
      (oneLtValuation _ 3 (ι.symm.toRingHom.comp (algebraMap _ _)) (isHomogeneousDvdCastRingHom 3 γ.1) fun i i' => (IsUnit.mul_left_dvd (PadicInt.isUnit_iff.2
        (PadicInt.norm_natCast_eq_one_iff.2 (by decide : Nat.Coprime 3 2)))).2 ?_))
    simpa [one_apply] using Int.cast_dvd_cast (α := ℤ_[3]) _ _ (b i i')
  refine ⟨c, N * (c' + 3).factorial, k ⊔ E ⊔ .adjoin ℚ {ζ}, mul_pos inlInr_2 (Nat.factorial_pos _), inferInstance, fun q v nd o => ?_⟩
  have ok := o.mono (le_sup_left.trans le_sup_left)
  obtain ⟨γ, m⟩ := (univPiFinset D _ k y hk).2.1 _ ok.aevalEqU
  have q3Impl : c' + 3 < q := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left N)
  obtain ⟨_, e, x, w, 𝔱, _, δ, h, -⟩ := prodEqZero q v y γ o.1 smImpl (hE _ _ (o.mono (le_sup_right.trans le_sup_left)).aevalEqU m) (by omega)
    ((o.mono le_sup_right).aevalEqU ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)) (g q v (fun h => nd (h.mul_right _)) ok) m
  obtain ⟨e0, -, ho, fx, ⟨_, -, -, d0, -⟩, ⟨-, -, B, -, hB, -⟩, ⟨P, p1, p2⟩, eq⟩ := h.frob
  obtain ⟨-, a1, a2, -⟩ := auImpl D x h.tor.1.1 δ ho.1 d0 ((submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 δ).mulVecLin .id)).2
    (fun a b => (matrixIdentity_8 δ a).trans (congrArg isAdicCompleteIdeal (fx a b))) h.tor.1.2.2)
  refine ⟨e, c * e, δ, e0, mul_pos c0 e0, ⟨((isUnit_iff_isUnit_det δ).2 d0.isUnit).map (Rat.castHom ℂ).mapMatrix,
    mapMatrixInProof (Rat.castHom ℂ) ho.1⟩, a1, fun b r => ⟨a2 b r, P, p1, ?_⟩, fun l fl j a lq ⟨u, m', ha⟩ => ?_⟩
  · have := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ δ (p := aeval (C ((q : ℚ) ^ c) * X) P) 
      ((aeval_algHom_apply ((aeval δ).restrictScalars ℤ) _ P).symm.trans ((congrArg (aeval · P) (by
        simp [Algebra.smul_def])).trans p2))) (mem_rootSet.1 r).2
    exact (congrArg (aeval · P) (by simp)).trans ((aeval_algHom_apply ((aeval b).restrictScalars ℤ) _ P).trans this)
  have cp := (Nat.coprime_primes fl.1 v.hp.1).2 lq
  have L : ∀ i, SubgroupZModCondition.subringInProof q (3 * l ^ i) := fun i => ⟨mul_pos three_pos (pow_pos fl.1.pos i), dvd_mul_right _ _,
    .mul_left ((Nat.coprime_primes Nat.prime_three v.hp.1).2 (by omega)) (cp.pow_left i)⟩
  obtain ⟨W, hW⟩ := addBound_87 (p := l) (fun i => (w (3 * l ^ i)).1) fun i => expSym_4 (dvd_mul_left _ 3)
    ((h.zModIdentity _ (L i)).2 _ (L _) (mul_dvd_mul_left 3 (pow_dvd_pow l i.le_succ)))
  have artinLSeriesCutOutInWeight_3 := existsIsAlgebraic_5 (L := D.L) hW (v := (w (3 * l ^ 1))⁻¹.1) (by rw [Units.inv_mul]; exact expSym_3) fun i x =>
    (((canonicalHeights D 3).1 _).1 (h.zModIdentity _ (L i)).1).1.1 x ▸ expSym_3
  have padicAlgCl_2 : ∀ A : FlipCondition D.n ℤ, matrixMvPolynomial j (isHomogeneousDvdCastRingHom l A) = A.map Int.cast := fun A => Matrix.ext fun _ _ =>
    map_intCast (j.comp PadicInt.Coe.ringHom) _
  refine ⟨matrixMvPolynomial j W, ?_, ?_⟩
  · have i := lv _ (inv_mem (h.zModIdentity _ (L 2)).1)
    rw [← one_mul (matrixMvPolynomial j W), ← (idealIdentityIdentity (w (3 * l ^ 2))).1, mul_assoc]
    refine mul_mem (lv _ (h.zModIdentity _ (L 2)).1) (inr D _ ⟨(IsUnit.of_mul_eq_one _ (idealIdentityIdentity _).1).mul (artinLSeriesCutOutInWeight_3.1.map _),
      (withLpEqStar i).1.mul (mapMatrixInProof _ artinLSeriesCutOutInWeight_3.2)⟩ ((congrArg CharZeroModelCondition_2 ((map_mul (matrixMvPolynomial j) _ W).trans (congrArg (· * _) (padicAlgCl_2 _)))).mp
        (oneLtValuation _ l j _ fun s t => (mulDvdPow l).trans (powIffMinpolyIdentity_2.2 ?_ s t))))
    rw [map_mul, minpolyIdentityIdentity_18, hW, ← map_mul, Units.inv_mul, map_one, map_one]
  generalize mvPolynomialInProof_20 : q ^ _ = d at hB
  have k : W * isHomogeneousDvdCastRingHom l B = d • (a ^ (c * e) * W) := aEqB_158 fun i => by
    obtain ⟨s, A, hA⟩ := eq _ (L i)
    have t : q ^ s • ((w (3 * l ^ i)).1 * B - d • (γ (3 * l ^ i) ^ (c * e) * (w (3 * l ^ i)).1)) = l ^ i • (3 * d) • A :=
      Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective (show (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _ by
        rw [map_nsmul, map_sub, map_mul _ _ B, map_nsmul, map_nsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix B = _ from hB,
          mul_smul_comm]
        simp only [← Nat.cast_smul_eq_nsmul ℚ]
        push_cast at hA ⊢
        linear_combination (norm := skip) (d : ℚ) • hA
        simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, SubgroupZModCondition.isAlgebraicIff]
        module)
    replace t := congrArg (algebraMapEqSingle (l ^ i)) t
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)), ← Nat.cast_smul_eq_nsmul (ZMod (l ^ i)) (l ^ i),
      ZMod.natCast_self, zero_smul, ((ZMod.isUnit_iff_coprime _ _).2 (cp.symm.pow s i)).smul_eq_zero, map_sub, sub_eq_zero] at t
    rw [map_mul, map_nsmul, map_mul, map_pow, minpolyIdentityIdentity_18, hW, powIffMinpolyIdentity.1 (ha i), ← map_mul, t, map_nsmul, map_mul, map_pow,
      show algebraMapEqSingle (l ^ i) (u _) = algebraMapEqSingle _ (γ (3 * l ^ i)) from AdelicGaloisAction.expSymIffCastRingHom.1 (expSym_2 ((fin D _ k y hk _ (pow_pos fl.1.pos i)).1 _ _ _ m' m)
        (((S.C D).wf _ _ _ _ m).2.2.2.1 _ _ (L i).1 (dvd_mul_left _ 3)))]
  replace k := congrArg (matrixMvPolynomial j) k
  rw [map_mul, map_nsmul, map_mul, map_pow, padicAlgCl_2, show B.map Int.cast = (d : ℂ) • idealEqFinrank δ ^ e from .trans (Matrix.ext fun s t => by
    simpa [SubgroupZModCondition.isAlgebraicIff] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hB s t)) (congrArg _ (map_pow (Rat.castHom ℂ).mapMatrix δ e)),
    mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ] at k
  exact smul_right_injective _ (Nat.cast_ne_zero.2 (mvPolynomialInProof_20 ▸ pow_ne_zero _ v.hp.1.ne_zero)) k

end PureShimura.FlipClosedCondition.K
