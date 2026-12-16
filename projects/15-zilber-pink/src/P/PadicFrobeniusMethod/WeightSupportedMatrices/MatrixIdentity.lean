import P.PadicFrobeniusMethod.WeightSupportedMatrices.YToLoc
import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeadSignEqNegOneOfNeg
import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix K A
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p n : ℕ} {𝔱 : CoeffConstantZeroCondition D.n} {X θ : FlipCondition D.n ℚ}
theorem intermediateFieldEqTop_3 {l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {Λ : ChevalleyGroups.LtImpl l} (σ : ChevalleyGroups.Std H) {F : Type} [Field F] [CharZero F] {S : Subring F} {g : FlipCondition n F}
    (h : g ∈ ChevalleyGroups.G H Λ S) : g⁻¹ ∈ ChevalleyGroups.G H Λ S ∧ Lie.IsUnitCondition H.L g := by
  have γ : ChevalleyGroups.TwoFamGenSymData H F := σ.valuationLtOne le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  obtain ⟨g', a, b, -⟩ := γ.mulEqOne h
  exact ⟨(inv_eq_right_inv b).symm ▸ a, γ.lieInProof_4 h⟩
theorem subIff_2 {R S : Type} [CommRing R] [CommRing S] (L : LieLattice n) (φ : R →+* S) (x : MatrixMvPolynomialCondition n R) : (ad L R x).map φ = ad L S (φ ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem matIdentity {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ submoduleInProof_2 𝔱) (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) : algebraicIndependentEqZero θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem submoduleLeW {W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} (h : ∀ a ∈ 𝔱, Rat.castHom ℂ ∘ a ∈ W) :
    Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ))) ≤ W := Submodule.span_le.2 (by
  rintro _ ⟨y, hy, rfl⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact (show Rat.castHom ℂ ∘ a = comapIdentity (isAdicCompleteIdeal a) from funext fun i => (Complex.ofReal_ratCast _).symm) ▸ h a ha
  | zero => exact (show 0 = comapIdentity 0 from funext fun i => Complex.ofReal_zero.symm) ▸ W.zero_mem
  | add x y _ _ a b => exact (show comapIdentity x + comapIdentity y = comapIdentity (x + y) from funext fun i => (Complex.ofReal_add _ _).symm) ▸ W.add_mem a b
  | smul c x _ a => exact (show (c : ℂ) • comapIdentity x = comapIdentity (c • x) from funext fun i => (Complex.ofReal_mul _ _).symm) ▸ W.smul_mem _ a)
theorem mulIdentity_1331 (g : subgroupInProof_12 D 𝒞) (hX : ∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) (f : DetTopCondition D g.𝔱 θ) : X * θ = θ * X := by
  obtain ⟨s, u, -, l, t⟩ := g.derivationEqTop
  obtain ⟨c, -, -, γ⟩ := s.mvPolynomialInProof_10
  obtain ⟨h, d, e, h0, -, sep⟩ := (γ c le_rfl ℂ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit).idealMemAdjoin
  replace u := (isUnit_iff_isUnit_det _).1 u
  have key : ∀ {X : FlipCondition D.n ℚ}, (∀ a ∈ g.𝔱, X * ad D.L ℚ a = ad D.L ℚ a * X) → ∀ i j, (g.P₀⁻¹ * (idealEqFinrank X * g.P₀)) i j ≠ 0 →
      g.H₀.wt i = g.H₀.wt j := fun {X} hX i j z => by_contra fun w => z (by
    have a : idealEqFinrank X * ad D.L ℂ (g.P₀ *ᵥ h) = ad D.L ℂ (g.P₀ *ᵥ h) * idealEqFinrank X :=
      submoduleLeW (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (idealEqFinrank X) ∘ₗ L.matrixInProof_14 D.L ℂ) (LinearMap.mulRight ℂ (idealEqFinrank X) ∘ₗ L.matrixInProof_14 D.L ℂ))
        (fun a m => show idealEqFinrank X * ad D.L ℂ _ = ad D.L ℂ _ * idealEqFinrank X by
          rw [← subIff_2]; exact (castEqMatrix _ _).symm.trans ((congrArg idealEqFinrank (hX a m)).trans (castEqMatrix _ _))) (t h h0)
    have b : g.P₀⁻¹ * (idealEqFinrank X * g.P₀) * diagonal d = diagonal d * (g.P₀⁻¹ * (idealEqFinrank X * g.P₀)) := by
      rw [← e, ← nonsing_inv_mul_cancel_left _ (ad g.H₀.L ℂ h * _) u, ← Matrix.mul_assoc g.P₀, Matrix.mul_assoc, Matrix.mul_assoc, l,
        Matrix.mul_assoc _ g.P₀, mul_nonsing_inv_cancel_left _ _ u, ← Matrix.mul_assoc (idealEqFinrank X), a, Matrix.mul_assoc]
    have := congrFun₂ b i j
    rw [mul_diagonal, diagonal_mul] at this
    exact (sep i j w).mul_right_eq_zero.1 (by linear_combination -this))
  have k := key fun a m => by rw [f.1.1, f.2.2 a m]
  have col : ∀ i j, g.H₀.wt j = 0 → (g.P₀⁻¹ * (idealEqFinrank θ * g.P₀)) i j = (Pi.single j 1 : MatrixMvPolynomialCondition D.n ℂ) i := fun i j z => by
    have : idealEqFinrank θ *ᵥ (g.P₀ *ᵥ Pi.single j 1) = g.P₀ *ᵥ Pi.single j 1 :=
      submoduleLeW (W := LinearMap.eqLocus (idealEqFinrank θ).mulVecLin LinearMap.id) (fun a m => funext fun i =>
        (RingHom.map_mulVec (Rat.castHom ℂ) θ a i).symm.trans (by rw [f.2.2 a m]; rfl))
        (t _ fun i w => Pi.single_eq_of_ne (fun e : i = j => w (e ▸ z)) _)
    have := congrFun (congrArg (g.P₀⁻¹ *ᵥ ·) this) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
    rw [← this, mulVec_single_one]; rfl
  generalize hT : g.P₀⁻¹ * (idealEqFinrank θ * g.P₀) = T at k col
  have dg : T = diagonal fun i => T i i := Matrix.ext fun i j => by
    by_cases c : i = j
    · rw [c, diagonal_apply_eq]
    rw [diagonal_apply_ne _ c]
    exact by_contra fun z => c (g.H₀.one i j (k i j z) fun w => z (by rw [col i j (k i j z ▸ w), Pi.single_eq_of_ne c]))
  have : g.P₀⁻¹ * (idealEqFinrank X * g.P₀) * T = T * (g.P₀⁻¹ * (idealEqFinrank X * g.P₀)) := Matrix.ext fun i j => by
    rw [dg, mul_diagonal, diagonal_mul]
    by_cases z : (g.P₀⁻¹ * (idealEqFinrank X * g.P₀)) i j = 0
    · rw [z, mul_zero, zero_mul]
    by_cases w : g.H₀.wt i = 0
    · rw [col i i w, col j j (key hX i j z ▸ w), Pi.single_eq_same, Pi.single_eq_same, mul_comm]
    · rw [g.H₀.one i j (key hX i j z) w, mul_comm]
  have := congrArg (g.P₀ * · * g.P₀⁻¹) this
  simp only [← hT, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, Matrix.mul_one, ← castEqMatrix] at this
  exact Matrix.map_injective Rat.cast_injective this
theorem existsMatrixTrace (φ : expAevalIdentity p →ₗ[ℚ] ℚ) (α : FlipCondition n ℚ) (u : FlipCondition n (expAevalIdentity p)) : (matrixInProof_10 p α * u).map φ = α * u.map φ ∧ (u * matrixInProof_10 p α).map φ = u.map φ * α := by
  have : ∀ i j w, φ (matrixInProof_10 p α i j * w) = α i j * φ w := fun i j w => by
    rw [← smul_eq_mul (α i j), ← map_smul]; exact congrArg φ (funext fun q => (Rat.smul_def _ _).symm)
  exact ⟨Matrix.ext fun i j => by simp only [map_apply, mul_apply, map_sum, this],
    Matrix.ext fun i j => by
      simp only [map_apply, mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, this, mul_comm]⟩
theorem bMemO {v : matrixInProof_3.valuationSubringInProof p} {m h} (t : matrixInProof_3.DimFinrankCondition v 𝔱 m h θ) : DetTopCondition D 𝔱 θ := let ⟨⟨_, k⟩, f, _⟩ := t
  ⟨k.2.1, (isUnit_det_of_right_inverse (mulEqOne_3 k)).ne_zero, f⟩
theorem matrixIdentity_694 [Fact p.Prime] (h3 : 3 < p) (matrixInProof_26 : CoreConditionSpanInsertCondition) (g : subgroupInProof_12 D 𝒞) {u : FlipCondition D.n (expAevalIdentity p)} {τ} (h : ExistsSingleSubfieldCondition 𝒞 D.y₀ D.y₀ u τ) (f : DetTopCondition D g.𝔱 θ) :
    u * matrixInProof_10 p θ = matrixInProof_10 p θ * u := by
  obtain ⟨-, w, m, l⟩ := h
  refine sub_eq_zero.1 (Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  have := mulIdentity_1331 g (X := u.map φ) (fun a ha => ?_) f
  · rw [← (existsMatrixTrace φ θ u).1, ← (existsMatrixTrace φ θ u).2] at this
    rw [Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 (congrFun₂ this i j)
  obtain ⟨d, A, -, d0, e, -⟩ := AdelicGaloisAction.existsElimInl a a
  have z : (ad D.L ℤ A).map (Int.cast : ℤ → ℚ) = (d : ℚ) • ad D.L ℚ a := (subIff_2 D.L (Int.castRingHom ℚ) A).trans (by
    rw [← L.matrixMapSmulEq, ← e]; rfl)
  have y : ad D.L ℝ D.y₀ *ᵥ isAdicCompleteIdeal (zeroLocusGt A) = 0 := by
    rw [L.mulVecDotProductEq, neg_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt A))).mulVecLin)).2 ?_ g.factorialBound.1.2.2
    rintro _ ⟨b, hb, rfl⟩
    refine funext fun i => ?_
    have := RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ (zeroLocusGt A)) b i
    rw [(g.factorialBound.2.1 _).1 (e ▸ g.𝔱.smul_mem _ ha) b hb, subIff_2] at this
    exact this.symm.trans (map_zero _)
  rw [← (existsMatrixTrace φ _ u).1, ← (existsMatrixTrace φ _ u).2, matrixIdentity_451 h3 ⟨d, _, _, d0, z, z, fun N n0 => expSymIffCastRingHom_3.2 ?_⟩ l l]
  rw [expSymIffCastRingHom_3.1 (((𝒞.wf _ _ _ _ m).2.2.2.2 N n0 A).1), map_mul, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply _ (ad _ _ _),
    subIff_2, subIff_2]
  exact congrArg (ad D.L _ · * _) (funext fun i => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 (matrixInProof_26 D 𝒞 τ _ w m A y N i n0)).symm)

end PureShimura.PadicFrobenius.Y
