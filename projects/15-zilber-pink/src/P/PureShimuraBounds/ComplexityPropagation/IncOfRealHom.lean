import P.PureShimuraBounds.ComplexityPropagation.TopToMatrixComp

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.MulVecSingleOneCastInjectiveTheory
open PureShimura PureShimura.L Matrix Finset PureShimuraBounds.AckLeAckLtAckRightTheory
open PureShimura.Top.U hiding subringInProof_5
open PureShimura.W (aevalIff_2)
variable {F G : Sc} {R n m k : ℕ}
theorem valuationEqAeval (x : MatrixMvPolynomialCondition n ℚ) : ∃ (d : ℚ) (z : MatrixMvPolynomialCondition n ℤ), d ≠ 0 ∧ zeroLocusGt z = d • x := by
  obtain ⟨⟨d, p⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z e using h
  exact ⟨d, z, Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero p), funext fun i => (e i).trans (zsmul_eq_mul _ _)⟩
theorem adjoinEqA (φ : Matrix (Fin n) (Fin m) ℤ) (z : MatrixMvPolynomialCondition m ℤ) : zeroLocusGt (φ *ᵥ z) = φ.map (Int.cast : ℤ → ℚ) *ᵥ zeroLocusGt z :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec φ z i
theorem subringExtEqCastHom (L : LieLattice n) (x : MatrixMvPolynomialCondition n ℤ) : ad L ℚ (zeroLocusGt x) = (ad L ℤ x).map (Int.cast : ℤ → ℚ) :=
  Matrix.ext fun _ _ => by
    simp only [ad, zeroLocusGt, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem inj {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] {φ : Matrix (Fin n) (Fin m) S} (h : φ.rank = m) :
    LinearMap.ker φ.mulVecLin = ⊥ := by
  have := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← rank, h, Module.finrank_fin_fun] at this
  exact Submodule.finrank_eq_zero.1 (by omega)
theorem mvPolynomialEqT {φ : Matrix (Fin n) (Fin m) ℚ} (h : LinearMap.ker φ.mulVecLin = ⊥) : ∃ ψ : Matrix (Fin m) (Fin n) ℚ, ψ * φ = 1 :=
  (φ.mulVecLin.exists_leftInverse_of_injective h).elim fun ψ e => ⟨LinearMap.toMatrix' ψ, ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e _⟩
theorem cardEqAlgebraMap {φ : Matrix (Fin n) (Fin m) ℚ} {χ : Matrix (Fin n) (Fin k) ℚ} {ψ : Matrix (Fin m) (Fin n) ℚ} (e : ψ * φ = 1)
    (h : ∀ i, ∃ y, φ *ᵥ y = χ *ᵥ Pi.single i 1) :
    φ * (ψ * χ) = χ := ext_of_mulVec_single fun i => (h i).elim fun y q => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← q, mulVec_mulVec y, e, one_mulVec]
theorem valuationLeCard_2 (l : CardCondition_2 F) (h : WithTopCondition F G) (ssImpl : SSImpl F) : MatrixSubmoduleCondition_4 G := by
  intro D H R φ y s subtypeMkInProof varLocalHeight injectiveIdentity subIsSymm e
  have g := h.1
  have b := s.1
  obtain ⟨m, χ, hFin, hInjectiveIdentity_59, hχ⟩ := ((ssImpl D R _ ⊥ s).2.2.2 injectiveIdentity).2.2.2.2.2
  obtain ⟨ψ, a⟩ := mvPolynomialEqT (inj subtypeMkInProof)
  obtain ⟨ω, a'⟩ : ∃ ω : Matrix (Fin m) (Fin D.n) ℚ, ω * χ.map (Int.cast : ℤ → ℚ) = 1 := mvPolynomialEqT (LinearMap.ker_eq_bot'.2 fun x q => by
    obtain ⟨d, z, d0, p⟩ := valuationEqAeval x
    obtain rfl := LinearMap.ker_eq_bot'.1 (inj hFin) z (funext fun i => Int.cast_eq_zero.1 (congrFun
      ((adjoinEqA χ z).trans (show _ = (0 : MatrixMvPolynomialCondition _ ℚ) by rw [p, mulVec_smul]; exact smul_eq_zero_of_right d q)) i))
    exact (smul_eq_zero_iff_right d0).1 (p.symm.trans (funext fun _ => Int.cast_zero)))
  have c1 : ∀ i, zeroLocusGt (Pi.single i 1 : MatrixMvPolynomialCondition m ℤ) = Pi.single i 1 := fun i => funext fun j => by simp [zeroLocusGt, Pi.single_apply]
  have f1 : φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = χ.map (Int.cast : ℤ → ℚ) := cardEqAlgebraMap a fun i => by rw [← c1, ← adjoinEqA]; exact (hχ _).2 ⟨_, rfl⟩
  have f2 : χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = φ := cardEqAlgebraMap a' fun i => by
    obtain ⟨d, z, d0, p⟩ := valuationEqAeval (φ *ᵥ Pi.single i 1)
    obtain ⟨w, rfl⟩ := (hχ z).1 ⟨d • Pi.single i 1, (mulVec_smul _ _ _).trans p.symm⟩
    exact ⟨d⁻¹ • zeroLocusGt w, by rw [mulVec_smul, ← adjoinEqA, p, inv_smul_smul₀ d0]⟩
  have a1 : ψ * χ.map (Int.cast : ℤ → ℚ) * (ω * φ) = 1 := by rw [Matrix.mul_assoc, f2, a]
  have a2 : ω * φ * (ψ * χ.map (Int.cast : ℤ → ℚ)) = 1 := by rw [Matrix.mul_assoc, f1, a']
  generalize ψ * χ.map (Int.cast : ℤ → ℚ) = β at f1 a1 a2
  have w : ∀ i, φ *ᵥ β *ᵥ Pi.single i 1 = zeroLocusGt (χ *ᵥ Pi.single i 1) := fun i => by rw [mulVec_mulVec, f1, adjoinEqA, c1]
  have zzImpl : ∀ i k j, ∃ z : ℤ, (z : ℚ) = ((ω * φ) *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := fun i k j => by
    have q : φ *ᵥ ad H.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1 = zeroLocusGt (ad D.L ℤ (χ *ᵥ Pi.single i 1) *ᵥ χ *ᵥ Pi.single j 1) := by
      rw [SubalgebraMatrixCondition_2.colIdentity varLocalHeight, w, w, adjoinEqA (ad _ _ _), subringExtEqCastHom]
    obtain ⟨z, u⟩ := (hχ _).1 ⟨_, q⟩
    exact ⟨z k, by rw [← mulVec_mulVec, q, u, adjoinEqA, mulVec_mulVec, a', one_mulVec]; rfl⟩
  obtain ⟨L, p, i1Impl, i2Impl, y0Impl, -, -⟩ := differentiableAtEqToP H a1 a2 zzImpl
  have matrixInProof_60 : m ≤ R := (finrankLeMinpoly a').2.trans s.2.1
  have lq : SubalgebraMatrixCondition_2 L D.L (φ * β) := SubalgebraMatrixCondition_2.mul (L' := H.L) i1Impl.2.2.1 varLocalHeight
  have lc : SubalgebraMatrixCondition_2 L D.L (mvPolynomialInProof_5 ℂ (φ * β)) := lq.ofRealIdentity_3 ℂ
  have sc : subringInProof_5 (F R) (mvPolynomialInProof_5 ℂ (φ * β)) := by rw [f1]; exact (hInjectiveIdentity_59.map (Int.castRingHom ℚ)).map (Rat.castHom ℂ)
  have nR : Fintype.card (Fin D.n) ≤ F^[2] R := prodGt (s.2.1.trans (up g R 0 2))
  have u : ∀ w w', submoduleInProof_32 (F R) w' → mvPolynomialInProof_5 ℂ (φ * β) * ad L ℂ w = ad D.L ℂ w' * mvPolynomialInProof_5 ℂ (φ * β) → subringInProof_5 (F^[4] R) (ad L ℂ w) := fun w w' o q i j =>
    submoduleEqM (F := F) l (containsSpecialLinear_2 g b 3) (matrixInProof_60.trans (up g R 0 3)) (x := (ad L ℂ w · j)) (Function.LeftInverse.injective (g := (mvPolynomialInProof_5 ℂ ω).mulVec) fun z => by
      rw [mulVec_mulVec, ← mvPolynomialIdentity_15, f1, a', mvPolynomialEqOne, one_mulVec]) (sc.mono (up g R 1 3)) (fun t => (congrArg (IsAlgebraicSubringCondition _) (congrFun (congrFun q t) j)).mpr
        (mulMemNonunits (F := F) g (containsSpecialLinear_2 g b 2) nR (subringInProof_73 (F := F) g (s.mono (le1Impl g R)) o) (sc.mono (up g R 1 2)) t j)) i
  have sl : submoduleInProof_25 (F^[4] R) L := ⟨containsSpecialLinear_2 g b _, matrixInProof_60.trans (up g R 0 4), fun i k j => rBound_9 (memLiftsLiftsIffCoeffLifts (Int.castRingHom ℂ) Int.cast_injective (by
    simpa [ad, Pi.single_apply] using u (Pi.single i 1) _ (by rw [mulVec_single_one]; exact fun t => sc t i) (lc _) k j))⟩
  have r : mvPolynomialInProof_5 ℝ (φ * β) * ad L ℝ (matrixInProof_4 (ω * φ) *ᵥ H.y₀) = ad D.L ℝ y * mvPolynomialInProof_5 ℝ (φ * β) := by
    rw [subIdentity, Matrix.sub_mul, sub_eq_zero] at e
    rw [lq.ofRealIdentity_3 ℝ, mvPolynomialIdentity_15, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact congrArg (· * mvPolynomialInProof_5 ℝ β) ((congrArg (fun v => ad D.L ℝ (mvPolynomialInProof_5 ℝ φ *ᵥ v) * mvPolynomialInProof_5 ℝ φ) y0Impl).trans e.symm)
  have r' : mvPolynomialInProof_5 ℂ (φ * β) * ad L ℂ (comapIdentity (matrixInProof_4 (ω * φ) *ᵥ H.y₀)) = ad D.L ℂ (comapIdentity y) * mvPolynomialInProof_5 ℂ (φ * β) := by
    rw [comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, show mvPolynomialInProof_5 ℂ (φ * β) = (mvPolynomialInProof_5 ℝ (φ * β)).map Complex.ofRealHom from Matrix.ext fun _ _ => by simp [mvPolynomialInProof_5]]
    exact Matrix.map_mul.symm.trans ((congrArg (fun M => M.map Complex.ofRealHom) r).trans Matrix.map_mul)
  have isSymmInProof_35 : submoduleInProof_32 (G R) (comapIdentity (matrixInProof_4 (ω * φ) *ᵥ H.y₀)) := (submoduleInProof_287 l sl p (u _ _ (submoduleInProof_32.mono (le1Impl g R) fun t => algebraMapIff_2 Complex.ofRealHom (subIsSymm t)) r')).mono
    (h.valuationBound_10 R 5)
  have sd : mvPowerSeries_3 ⟨m, L, _, p⟩ (G R) := submoduleIff_6.2 ⟨sl.mono (h.valuationBound_10 R 4), fun i => memLiftsLiftsIffCoeffLifts Complex.ofRealHom Complex.ofReal_injective (isSymmInProof_35 i)⟩
  exact ⟨⟨m, L, _, p⟩, β, ω * φ, χ, i1Impl, i2Impl, a1, a2, y0Impl, sd, hInjectiveIdentity_59.mono (h.valuationBound_10 R 1), f1.symm, hχ⟩
theorem finSigmaFinEquivMatrix (h : WithTopCondition F G) : ContainsSpecialLinearTopCondition_2 G := by
  intro R m H b hm s
  have g := h.1
  obtain ⟨D, ι, π, d⟩ := existsLinearMapAddIdentity H
  let e := (finSigmaFinEquiv (n := fun j => (H j).n)).symm
  obtain ⟨β, β', e1, e2⟩ : ∃ (β : Matrix _ _ ℚ) (β' : Matrix _ _ ℚ), (∀ x a, β x a = ι (e a).1 x (e a).2) ∧ ∀ a x, β' a x = π (e a).1 (e a).2 x :=
    ⟨of _, of _, fun _ _ => rfl, fun _ _ => rfl⟩
  have o : ∀ i j k l, (π i * ι j) k l = if (⟨i, k⟩ : Σ j, Fin (H j).n) = ⟨j, l⟩ then 1 else 0 := fun i j k l => by
    obtain rfl | q := eq_or_ne j i
    · simp [(d.smImpl j).one, one_apply]
    · rw [d.killingFormEqZero i j q, if_neg fun u => q (congrArg Sigma.fst u).symm]; rfl
  have a : β * β' = 1 := d.sum ▸ Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, Matrix.sum_apply]
    exact (e.sum_comp fun p => ι p.1 x p.2 * π p.1 p.2 y).trans (Fintype.sum_sigma _)
  have a' : β' * β = 1 := Matrix.ext fun x y => by
    simp only [mul_apply, e1, e2, one_apply, ← e.injective.eq_iff]; exact o _ _ _ _
  have z : ∀ P : ℚ → Prop, P 0 → P 1 → ∀ j x k, P ((β' * ι j) x k) ∧ P ((π j * β) k x) := fun P p q j x k => by
    simp only [mul_apply, e1, e2]
    constructor <;> rw [← mul_apply, o] <;> split_ifs <;> assumption
  have c : ∀ i k j, (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k =
      (β' * ι (e i).1 * ((H (e i).1).L.c (e i).2).map (Int.cast : ℤ → ℚ) * (π (e i).1 * β) : Matrix _ _ ℚ) k j := fun i k j => by
    rw [show β *ᵥ Pi.single i 1 = ι (e i).1 *ᵥ Pi.single (e i).2 1 from funext fun x => by simp [e1], (d.smImpl _).inc,
      show ad (H (e i).1).L ℚ (Pi.single (e i).2 1) = ((H (e i).1).L.c (e i).2).map Int.cast by simp [ad, Pi.single_apply],
      mulVec_mulVec, mulVec_mulVec, mulVec_single_one]
    simp only [Matrix.mul_assoc]; rfl
  have existsEqNegOfNatSmul := z (· ∈ (Int.castRingHom ℚ).range) (zero_mem _) (one_mem _)
  have logDetEqMax := z (IsAlgebraicSubringCondition R) (subringCard (b2Impl b)) (filterIff_2 b)
  obtain ⟨L, p, -, -, y, t, hc⟩ := differentiableAtEqToP D a a' fun i k j => by
    rw [c, mul_apply]
    refine (Int.castRingHom ℚ).mem_range.1 (sum_mem fun u _ => mul_mem ?_ (existsEqNegOfNatSmul _ _ _).2)
    rw [mul_apply]
    exact sum_mem fun v _ => mul_mem (existsEqNegOfNatSmul _ _ _).1 ((Int.castRingHom ℚ).mem_range_self _)
  refine ⟨⟨_, L, _, p⟩, fun j => β' * ι j, fun j => π j * β, ⟨fun j => ⟨?_, fun x => ?_, t.continuousLinearMapProj.mul (d.smImpl j).continuousLinearMapProj⟩, ?_, fun i j q => ?_,
    fun j => ?_⟩, submoduleMono (h.valuationBound_10 R 2) (submoduleIff_6.2 ⟨⟨containsSpecialLinear_2 g b _, ?_, fun i k j => isAlgebraicIff ((hc i k j).trans (c i k j)) ?_⟩, fun i => ?_⟩),
    fun j => ⟨fun x k => subringMono (logDetEqMax j x k).1 (h.valuationBound_10 R 0), fun k x => subringMono (logDetEqMax j x k).2 (h.valuationBound_10 R 0)⟩⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, (d.smImpl j).one]
  · simp only [← mulVec_mulVec, t.inc, (d.smImpl j).inc, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_sum]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, d.sum, Matrix.one_mul, Matrix.mul_one, a']
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, a, Matrix.one_mul, d.killingFormEqZero i j q]
  · exact (congrArg (· *ᵥ _) (mvPolynomialIdentity_15 (R := ℝ) _ _)).trans ((mulVec_mulVec _ _ _).symm.trans ((congrArg _ y).trans (d.y0Impl j)))
  · exact (Finset.sum_le_card_nsmul _ _ R fun j _ => (s j).2.1.1).trans ((mulLeMax (prodGt hm) le_rfl).trans ((submoduleCompletionMonotoneIterate g b (k := 1)).trans (up g R 1 2)))
  · exact mulMemNonunits (F := F) g (factorialBoundIdentity g b) (prodGt ((s _).2.1.1.trans (le1Impl g R))) (mulMemNonunits g b (prodGt (s _).2.1.1) (fun x k => (logDetEqMax _ x k).1)
      fun u v => subringInProof_14 ((s _).2.1.2 _ u v) (b2Impl b)) (fun k x => subringMono (logDetEqMax _ x k).2 (le1Impl g R)) k j
  · have : (matrixInProof_4 β' *ᵥ D.y₀) i = (H (e i).1).y₀ (e i).2 := by
      rw [← d.y0Impl (e i).1]; simp only [mulVec, dotProduct, matrixInProof_4, map_apply, e2]
    exact (congrArg (IsAlgebraicSubringCondition _) this).mpr (subringMono ((submoduleIff_6.1 (s _)).2 _) (up g R 0 2))
end PureShimuraBounds.ComplexityBounds.MulVecSingleOneCastInjectiveTheory
