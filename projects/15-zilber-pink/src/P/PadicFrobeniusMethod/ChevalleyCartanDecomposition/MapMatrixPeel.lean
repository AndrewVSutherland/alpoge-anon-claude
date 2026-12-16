import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MvPolynomialEqEval
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Trans
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringFac

set_option autoImplicit false
noncomputable section
namespace PureShimura.sourceInProof_2
open Matrix PureShimura.L PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open Decompositions (StdIsUnitSepKaData MemToSubringFacToSubringData logBound_4)
variable {n l k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R O : Type} [CommRing R] [CommRing O] {Λ : LtImpl l} {ρ μ : Fin l → ℤ} {S : Set (Fin l → ℤ)}
  {g g' u w : FlipCondition n R} {y y' : MatrixMvPolynomialCondition n R} {M : FlipCondition n O} {f : O →+* R}
theorem evalIdentity_7 : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
theorem auxTerm (singleMembership : Function.Injective f) : Function.Injective (f.mapMatrix : FlipCondition n O → FlipCondition n R) := fun _ _ h => Matrix.map_injective singleMembership h
theorem mapMatrixMemSubmodule (f : O →+* R) (h : M ∈ submoduleInProof_7 H O S) : f.mapMatrix M ∈ submoduleInProof_7 H R S := fun i j e => by
  rw [RingHom.mapMatrix_apply, map_apply, h i j e, map_zero]
theorem mMemSubmodule_2 (singleMembership : Function.Injective f) (h : f.mapMatrix M ∈ submoduleInProof_7 H R S) : M ∈ submoduleInProof_7 H O S := fun i j e =>
  singleMembership ((h i j e).trans f.map_zero.symm)
theorem mapMatrixIdentity_8 (f : O →+* R) (y : MatrixMvPolynomialCondition n O) : f.mapMatrix (ad H.L O y) = ad H.L R (f ∘ y) := by
  ext; simp [ad, Matrix.sum_apply]
theorem aevalSubEqZero (singleMembership : Function.Injective f) (h : MvPolynomialIsHomogeneousCondition H.L (f.mapMatrix M)) : MvPolynomialIsHomogeneousCondition H.L M :=
  aevalInProof_4 fun i => sub_eq_zero.1 (auxTerm singleMembership (by rw [mapMatrixIdentity_14, h, sub_self, map_zero]))
theorem mulAssocMulNonsingInvCancelLeft (a : IsUnitCondition H.L g) (b : IsUnitCondition H.L g') : IsUnitCondition H.L (g * g') := ⟨a.1.mul b.1, MvPolynomialIsHomogeneousCondition.mul a.2 b.2⟩
theorem mapMatrixInProof_2 (f : O →+* R) (a : IsUnitCondition H.L M) : IsUnitCondition H.L (f.mapMatrix M) := ⟨a.1.map _, mapMatrixInProof_6 f a.2⟩
theorem mulEqLie (a : IsUnitCondition H.L g) : ∃ g', IsUnitCondition H.L g' ∧ g * g' = 1 ∧ g' * g = 1 :=
  let ⟨u, e⟩ := a.1; ⟨u⁻¹.1, ⟨u⁻¹.isUnit, MvPolynomialIsHomogeneousCondition.fderivIdentity a.2 (e ▸ u.mul_inv)⟩, e ▸ u.mul_inv, e ▸ u.inv_mul⟩
theorem diagonalIdentity_11 (h : g ∈ submoduleInProof_7 H R (evalGt Λ μ)) (d : ℤ → R) : (g * diagonal fun i => d (H.wt i ⬝ᵥ μ)) = (diagonal fun i => d (H.wt i ⬝ᵥ μ)) * g := by
  ext a b
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases c : H.wt a - H.wt b ∈ evalGt Λ μ
  · rw [show H.wt a ⬝ᵥ μ = H.wt b ⬝ᵥ μ from sub_eq_zero.1 ((sub_dotProduct _ _ μ).symm.trans (Decompositions.subalgebraIff.1 c).2)]
  · rw [h a b c, mul_zero, mul_zero]

variable (H Λ ρ k) in
def subInProof_13 (g : FlipCondition n R) (y : MatrixMvPolynomialCondition n R) : Prop := ad H.L R y ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ρ k) ∧ g - 1 - ad H.L R y ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ρ (k + 1))
theorem subInProof_13.intermediateFieldGt (h : subInProof_13 k H Λ ρ g y) : g - 1 ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ρ k) := by simpa using add_mem (subringInProof_39 h.2 k.le_succ) h.1
theorem subInProof_13.mul (h : subInProof_13 k H Λ ρ g y) (h' : subInProof_13 k H Λ ρ g' y') : subInProof_13 k H Λ ρ (g * g') (y + y') :=
  ⟨by rw [addIdentity_2]; exact add_mem h.1 h'.1, by
    rw [addIdentity_2, show g * g' - 1 - (ad H.L R y + ad H.L R y') = g - 1 - ad H.L R y + (g' - 1 - ad H.L R y') + (g - 1) * (g' - 1) by noncomm_ring]
    exact add_mem (add_mem h.2 h'.2) (subringInProof_39 (mulLeMax_3 evalIdentity_7 h.intermediateFieldGt h'.intermediateFieldGt) (by omega))⟩
theorem subInProof_13.map {y : MatrixMvPolynomialCondition n O} (h : subInProof_13 k H Λ ρ M y) (f : O →+* R) : subInProof_13 k H Λ ρ (f.mapMatrix M) (f ∘ y) :=
  ⟨mapMatrixIdentity_8 f y ▸ mapMatrixMemSubmodule f h.1, by have := mapMatrixMemSubmodule f h.2; rwa [map_sub, map_sub, map_one, mapMatrixIdentity_8] at this⟩
theorem subInProof_13.ex (γ : TwoFamGenSymData H R) (h : MvPolynomialIsHomogeneousCondition H.L g) (e : g - 1 ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ρ k)) : ∃ y, subInProof_13 k H Λ ρ g y := submoduleMembership_46 γ (by simpa using h) e
theorem subInProof_13.submoduleEqM (γ : TwoFamGenSymData H R) (h : subInProof_13 k H Λ ρ g y) (h' : subInProof_13 k H Λ ρ g y') {i} (hi : H.wt i ∉ mvPolynomialInProof_3 Λ ρ (k + 1)) : y i = y' i :=
  sub_eq_zero.1 (γ.valueEqZero_7 (y := y - y') (by have := sub_mem h'.2 h.2; rwa [sub_sub_sub_cancel_left, ← subIdentity] at this) hi)
theorem subInProof_13.exp (γ : TwoFamGenSymData H R) (hy : ∀ i, H.wt i ∉ mvPolynomialInProof_3 Λ ρ k → y i = 0) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, subInProof_13 k H Λ ρ u y :=
  let ⟨u, a, b⟩ := γ.subMemSubmodule_4 hy; ⟨u, a, submoduleMembership_7 hy, b⟩

variable (H f) in
def submonoidInProof_17 : Submonoid (FlipCondition n R) where
  carrier := {g | ∃ M, IsUnitCondition H.L M ∧ f.mapMatrix M = g}
  one_mem' := ⟨1, ⟨isUnit_one, submonoidDepCondition⟩, map_one _⟩
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mulAssocMulNonsingInvCancelLeft ha hb, map_mul _ _ _⟩
theorem mulIdentity_753 (h : g ∈ submonoidInProof_17 H f) : ∃ g' ∈ submonoidInProof_17 H f, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨M, a, rfl⟩ := h
  obtain ⟨M', b, c, d⟩ := mulEqLie a
  exact ⟨_, ⟨M', b, rfl⟩, by rw [← map_mul, c, map_one], by rw [← map_mul, d, map_one]⟩
theorem gMemSubmonoid_3 (h : g * g' ∈ submonoidInProof_17 H f) (h' : g' ∈ submonoidInProof_17 H f) : g ∈ submonoidInProof_17 H f := by
  obtain ⟨a, b, c, -⟩ := mulIdentity_753 h'
  have := mul_mem h b
  rwa [mul_assoc, c, mul_one] at this
theorem gMemSubmonoid_2 (γ : TwoFamGenSymData H O) (singleMembership : Function.Injective f) (h : IsUnitCondition H.L g) (e : ∀ a b, ∃ y, f y = g a b) : g ∈ submonoidInProof_17 H f := by
  choose M hM using e
  obtain rfl : f.mapMatrix (of M) = g := Matrix.ext hM
  obtain ⟨g', -, c, -⟩ := mulEqLie h
  have := congrArg det (MvPolynomialIsHomogeneousCondition.isKillingDistinct h.2 c)
  rw [det_mul, det_mul, det_transpose, ← RingHom.map_det, detIdentity_10, ← map_intCast f, ← detIdentity_10, ← map_mul, ← map_mul] at this
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right ((singleMembership this).symm ▸ γ.isKillingDistinct)), aevalSubEqZero singleMembership h.2⟩, rfl⟩

section
variable {φ : O →+* O} {ψ : R →+* R} {c : ℚ →+* R} (hψ : ∀ a, ψ (f a) = f (φ a))
include hψ
theorem mapMatrixMemSubmonoid (h : g ∈ submonoidInProof_17 H f) : ψ.mapMatrix g ∈ submonoidInProof_17 H f := by
  obtain ⟨M, a, rfl⟩ := h
  exact ⟨_, mapMatrixInProof_2 φ a, Matrix.ext fun _ _ => (hψ _).symm⟩
omit hψ in
theorem mapMatrixIdentity_29 (g : FlipCondition n ℚ) : ψ.mapMatrix (c.mapMatrix g) = c.mapMatrix g :=
  Matrix.ext fun _ _ => congrFun (congrArg DFunLike.coe (Subsingleton.elim (ψ.comp c) c)) _
variable (γ : StdIsUnitSepKaData H O) (γ₀ : TwoFamGenSymData H ℚ) (singleMembership : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
include γ γ₀ singleMembership as
omit hψ in
theorem polynomialIdentity_2 (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ ρ) (hw : w ∈ submonoidInProof_17 H f) (e : ψ.mapMatrix u = w * u) (hk : u - 1 ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ρ k)) :
    ∃ v ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ u₀ ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ρ (k + 1)) := by
  have δ := (γ.map f).toTwoFamGenSymData
  obtain ⟨y, hy⟩ := subInProof_13.ex δ (δ.lamIff.1 hu).1 hk
  obtain ⟨u', hu', e1, -⟩ := δ.invInv hu
  obtain ⟨W, hW, rfl⟩ := hw
  have d := sub_mem (hy.map ψ).intermediateFieldGt hk
  have w1Impl := add_mem d (subringInProof_39 (mulLeMax_3 evalIdentity_7 d (δ.lamIff.1 hu').2) (by omega : k ≤ _))
  rw [e, mul_sub, mul_one, add_sub_cancel, sub_sub_sub_cancel_right, sub_mul, mul_assoc, e1, mul_one] at w1Impl
  obtain ⟨y', hy'⟩ := subInProof_13.ex γ.toTwoFamGenSymData hW.2 (mMemSubmodule_2 singleMembership (by rw [map_sub, map_one]; exact w1Impl))
  have : ∀ i, ∃ q b, (H.wt i ∉ mvPolynomialInProof_3 Λ ρ k → q = 0 ∧ b = 0) ∧ (H.wt i ∉ mvPolynomialInProof_3 Λ ρ (k + 1) → y i = f b + c q) := fun i => by
    by_cases h : H.wt i ∈ mvPolynomialInProof_3 Λ ρ k ∧ H.wt i ∉ mvPolynomialInProof_3 Λ ρ (k + 1)
    · have z := (hy'.map f).mul hy
      rw [← e] at z
      have z := subInProof_13.submoduleEqM δ (hy.map ψ) z h.2
      obtain ⟨q, b, a⟩ := as (y i) (y' i) (sub_eq_of_eq_add z)
      exact ⟨q, b, fun a => absurd h.1 a, fun _ => a⟩
    · exact ⟨0, 0, fun _ => ⟨rfl, rfl⟩, fun a => by rw [δ.valueEqZero_7 hy.1 fun b => h ⟨b, a⟩, map_zero, map_zero, add_zero]⟩
  choose q b h0 h1 using this
  obtain ⟨v, hvImpl, l1⟩ := subInProof_13.exp γ.toTwoFamGenSymData (y := -b) fun i a => neg_eq_zero.2 (h0 i a).2
  obtain ⟨u₀, minimalPeriodInProof, l2Impl⟩ := subInProof_13.exp γ₀ (y := -q) fun i a => neg_eq_zero.2 (h0 i a).1
  have := add_mem (((l1.map f).mul hy).mul (l2Impl.map c)).2 (submoduleMembership_7 (y := f ∘ (-b) + y + c ∘ (-q)) fun i a => by simp [h1 i a])
  exact ⟨v, hvImpl, u₀, minimalPeriodInProof, by rwa [sub_add_cancel] at this⟩
theorem peel (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ ρ) (hw : w ∈ submonoidInProof_17 H f) (e : ψ.mapMatrix u = w * u) :
    ∃ u₀ ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, u * c.mapMatrix u₀ ∈ submonoidInProof_17 H f := by
  have ia : ∀ v ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring O) ρ, f.mapMatrix v ∈ submonoidInProof_17 H f := fun v a => ⟨v, γ.toTwoFamGenSymData.lieInProof_4 (gMembership_2 a), rfl⟩
  have : ∀ k, ∃ v ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ u₀ ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, f.mapMatrix v * u * c.mapMatrix u₀ - 1 ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 1, one_mem _, by rw [map_one, map_one, one_mul, mul_one]; exact ((γ.map f).lamIff.1 hu).2⟩
    | succ k ih =>
      obtain ⟨v, hvImpl, u₀, h₀, h⟩ := ih
      obtain ⟨v', a, -, b⟩ := mulIdentity_753 (ia v hvImpl)
      obtain ⟨v₁, hv₁, u₁, h₁, h⟩ := polynomialIdentity_2 γ γ₀ singleMembership as (mul_mem (mul_mem (mapMatrixMemTop_2 f γ.two hvImpl) hu) (mapMatrixMemTop_2 c γ₀.two h₀))
        (mul_mem (mul_mem (mapMatrixMemSubmonoid hψ (ia v hvImpl)) hw) a) (by
          rw [map_mul, map_mul, mapMatrixIdentity_29, e]; simp only [mul_assoc]; rw [← mul_assoc v', b, one_mul]) h
      exact ⟨_, mul_mem hv₁ hvImpl, _, mul_mem h₀ h₁, by simpa only [map_mul, mul_assoc] using h⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun x : Fin n × Fin n => ((H.wt x.1 - H.wt x.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, hvImpl, u₀, h₀, h⟩ := this B
  obtain ⟨v', a, -, b⟩ := mulIdentity_753 (ia v hvImpl)
  have z : f.mapMatrix v * u * c.mapMatrix u₀ = 1 := sub_eq_zero.1 (Matrix.ext fun i j => h i j fun a => by
    have := a.2; have := hB (i, j); dsimp only at this; omega)
  exact ⟨u₀, h₀, by rwa [← one_mul (u * _), ← b, mul_assoc, ← mul_assoc _ u, z, mul_one]⟩
end

theorem algebraMapIdentity_4 {F : Type} [Field F] {f : O →+* F} {φ : O →+* O} {ψ : F →+* F} {c : ℚ →+* F} (hψ : ∀ a, ψ (f a) = f (φ a))
    (γ : StdIsUnitSepKaData H O) (γ₀ : TwoFamGenSymData H ℚ) (singleMembership : Function.Injective f) (as : ∀ a b, ψ a - a = f b → ∃ q b, a = f b + c q)
    {V : ValuationSubring F} (hV : ∀ a, a ∈ V ↔ ∃ b, f b = a) {ϖ : ℚˣ}
    (traceEqZero : ∀ a : Fˣ, ∃ (r : ℤ) (u : Oˣ), a = Units.map c ϖ ^ r * Units.map f.toMonoidHom u) {g w k : FlipCondition n F} (hg : IsUnitCondition H.L g)
    (hk : k ∈ G H ⊤ ⊤) (e1 : g = f.mapMatrix M * k) (hs : g ∈ submoduleInProof_7 H F (evalGt ⊤ μ)) (hw : w ∈ submonoidInProof_17 H f) (e : ψ.mapMatrix g = w * g) :
    ∃ m ∈ G H (evalGt ⊤ μ) ⊤, g * c.mapMatrix m ∈ submonoidInProof_17 H f := by
  have δ := (γ.map f).toTwoFamGenSymData
  have fractionRing_12 : StdIsUnitSepKaData H V.toSubring := γ.map (f.codRestrict V.toSubring fun a => (hV _).2 ⟨a, rfl⟩)
  have IsRelPrimeEncardCondition : ∀ {Λ g}, g ∈ G H Λ V.toSubring → g ∈ submonoidInProof_17 H f := fun h => gMemSubmonoid_2 γ.toTwoFamGenSymData singleMembership (δ.lieInProof_4 h) fun a b => (hV _).1 (aMembership_3 fractionRing_12.two h a b)
  obtain ⟨ρ, tendstoGtAtTop, r1, -⟩ := γ.hasFDerivAtIdentity.refine μ
  obtain ⟨k', hk', kkImpl, -⟩ := δ.mulEqOne hk
  obtain ⟨u, hu, t, ht, k₀, hk₀, rfl⟩ := fractionRing_12.matrixEqSubmodule (μ := ρ) (fun i a _ => tendstoGtAtTop i a) hk'
  have z : ∀ v ∈ evalGt ⊤ μ, v ∈ (⊤ : LtImpl l) ∧ v ⬝ᵥ μ = 0 := fun v => Decompositions.subalgebraIff.1
  obtain ⟨m, hm, N, hN, e2⟩ := δ.mvPolynomialEqMul_6 z (mul_mem (δ.mvPolynomialLeSubmonoid z (fun v a b => Decompositions.subalgebraIff.2 ⟨a, b⟩) r1 hu) (δ.gMemSubmonoid z (gMembership ht)))
  obtain ⟨_, ⟨K, -, rfl⟩, k1Impl, -⟩ := mulIdentity_753 (IsRelPrimeEncardCondition hk₀)
  have e3Impl : g * m * N = f.mapMatrix (M * K) := by
    rw [map_mul, mul_assoc, ← e2, e1, mul_assoc, ← mul_one (u * t), ← k1Impl, ← mul_assoc (u * t), ← mul_assoc k, kkImpl, one_mul]
  have idealIdentity := mulMemSubmodule hs (Decompositions.gMemSubmodule hm) evalIdentity_7
  have i1Impl : g * m ∈ submonoidInProof_17 H f := gMemSubmonoid_2 γ.toTwoFamGenSymData singleMembership (mulAssocMulNonsingInvCancelLeft hg (δ.lieInProof_4 hm)) fun a b => by
    by_cases h : H.wt a - H.wt b ∈ evalGt ⊤ μ
    · have := mulMemSubmodule (S'' := {v | 0 < v ⬝ᵥ μ}) idealIdentity (δ.lamIff.1 hN).2
        (fun v x w y => by rw [Set.mem_setOf_eq, add_dotProduct, (z v x).2, zero_add]; exact y.2) a b (z _ h).2.not_gt
      rw [mul_sub, mul_one, e3Impl, Matrix.sub_apply, sub_eq_zero] at this
      exact ⟨_, this⟩
    · exact ⟨0, by rw [map_zero, idealIdentity a b h]⟩
  obtain ⟨u, hu, t, ht, k₁, hk₁, rfl⟩ := fractionRing_12.matrixEqSubmodule (μ := ρ) (fun i a _ => tendstoGtAtTop i a) hm
  obtain ⟨τ, -, rfl⟩ := Decompositions.coeffIff.1 ht
  choose r ε hτ using fun k => traceEqZero (τ k)
  have etaleLam : logBound_4 H τ = H.finrankEqSubmodule r (Units.map c ϖ) * logBound_4 H fun k => Units.map f.toMonoidHom (ε k) := by
    rw [Decompositions.logBoundIdentity_2, Decompositions.logBoundIdentity]; exact congrArg _ (funext hτ)
  obtain ⟨y, hy, e4⟩ := Decompositions.mulIdentity_81 (Decompositions.subringMembership_5 (-r) (Units.map c ϖ)) hu
  have e5 : u * H.finrankEqSubmodule r (Units.map c ϖ) = H.finrankEqSubmodule r (Units.map c ϖ) * y := by
    rw [← one_mul u, ← Decompositions.powIdentity_13 (H := H) r (Units.map c ϖ), mul_assoc _ _ u, e4, mul_assoc, mul_assoc,
      mul_eq_one_comm.1 (Decompositions.powIdentity_13 (H := H) (R := F) r (Units.map (c : ℚ →* F) ϖ)), mul_one]
  rw [etaleLam, ← mul_assoc, ← mul_assoc u, e5, ← mul_assoc, ← mul_assoc, ← mapMatrixEqUnits] at i1Impl
  have i2Impl := gMemSubmonoid_3 (gMemSubmonoid_3 i1Impl (IsRelPrimeEncardCondition hk₁)) (IsRelPrimeEncardCondition (Λ := ⊤) (gMembership (Decompositions.coeffIff.2
    ⟨_, fun k => ⟨(hV _).2 ⟨_, rfl⟩, (hV _).2 ⟨(ε k)⁻¹.1, rfl⟩⟩, rfl⟩)))
  obtain ⟨y', hy', y1Impl, -⟩ := δ.invInv hy
  obtain ⟨a, ha, -, a1⟩ := mulIdentity_753 (mapMatrixMemSubmonoid hψ i2Impl)
  obtain ⟨u₀, h₀, i3Impl⟩ := peel hψ γ γ₀ singleMembership as hy' (mul_mem (mul_mem ha hw) i2Impl) (by
    rw [← one_mul (ψ.mapMatrix y'), ← a1, mul_assoc, ← map_mul, mul_assoc _ y, y1Impl, mul_one, map_mul, mapMatrixIdentity_29, e]
    simp only [mul_assoc, y1Impl, mul_one])
  have := mul_mem i2Impl i3Impl
  rw [← mul_assoc, mul_assoc _ y, y1Impl, mul_one, mul_assoc, ← map_mul] at this
  exact ⟨_, mul_mem (gMembership (Decompositions.subringMembership_5 r ϖ)) (gMembership_2 h₀), this⟩

end PureShimura.sourceInProof_2
