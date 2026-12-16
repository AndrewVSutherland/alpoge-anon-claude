import P.PadicFrobeniusMethod.FormalEtaleness.MvPowerSeriesIsRegular
import P.PadicFrobeniusMethod.FrobeniusDeformations.K1MemSetOf
import P.PadicFrobeniusMethod.WeightSupportedMatrices.LeJacobsonBotPad
import P.PadicFrobeniusMethod.WeightSupportedMatrices.ScalarColumnImage2

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.IsOpenConvexCondition
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open PureShimura.FrobeniusLifts (PadEtaleLamValuationBoundLeData valuationBound_17 elimMono_2 flatInProof_2 spanInProof_3 atomBound spanInProof_2 flatStarIdentity Et cEqZero)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : FlipCondition n A}
  {Z Z' : MatrixMvPolynomialCondition n A}

variable (p H μ) in
structure submoduleSubmonoidEnd : Prop where
  hp : p.Prime
  o : p ≠ 2
  valuationLtOne : ∀ {A : Type} [CommRing A], IsRegularIsAdicCompleteCondition p A → TwoFamGenSymData H μ A
  grImpl : ∀ {A : Type} [CommRing A] {Λ} {g : FlipCondition n A}, IsRegularIsAdicCompleteCondition p A → g ∈ ChevalleyGroups.G H Λ ⊤ → DerivationSubmoduleDiagonalCondition H Λ g
  wn : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : HasDerivAtCondition n m R} {φ : A →+* A} {x G}, a.SubringLamCondition p H μ Λ → IsRegularIsAdicCompleteCondition p A → Lift p φ →
    repEqZero p H a φ x G → submoduleInProof_38 p H μ Λ G ∧ ∀ d, MvPowerSeriesLiftCondition H a a d x (φ.comp x) G
  idealIdentity : ∀ {Λ m} {R A : Type} [CommRing R] [CommRing A] {a : HasDerivAtCondition n m R} {Z}, a.SubringLamCondition p H μ Λ → IsRegularIsAdicCompleteCondition p A → SubmoduleCondition H μ Λ Z → ∀ x : R →+* A,
    ∃! x', distLeAdd (idealValuationSubring p A) x x' ∧ ∃ Y, PrimrecPrimrecRelCondition H a (idealValuationSubring p A) x x' Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * ex H ((p : A) • Z))
theorem subfieldInProof_5 (s : ChevalleyGroups.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → submoduleSubmonoidEnd p H μ := by
  obtain ⟨c, c0, h⟩ := algebIdentity s
  obtain ⟨c1, -, h1⟩ := PureShimura.FrobeniusLifts.starIdentity_3 _ _ H s
  obtain ⟨c2, -, h2⟩ := PureShimura.FrobeniusLifts.idealIdentity _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P natDegreeEqQ f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P natDegreeEqQ).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (spanInProof_2 hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have powEqDet : IsUnit (2 * 3 : A) := by convert E.powEqDet using 1; norm_num
  have γ : ChevalleyGroups.TwoFamGenSymData H A := ⟨isUnit_of_mul_isUnit_left powEqDet, isUnit_of_mul_isUnit_right powEqDet, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.expIdentity i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from ChevalleyGroups.derivativeEqCoeff i] at this
    rw [ChevalleyGroups.derivativeEqCoeff]; exact this⟩
  obtain ⟨g', -, e⟩ := ChevalleyGroups.Decompositions.mulEqOne γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), ChevalleyGroups.Decompositions.logBoundDiagonal γ h⟩, fun i j z => by_contra fun c =>
    z (ChevalleyGroups.Decompositions.gMemSubmodule h i j c)⟩
theorem subfieldImp {Q : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop}
    (h : ∀ p n l (H : SingleSubmoduleSpanCoprimeData n l) μ Λ c, submoduleSubmonoidEnd p H μ → Q p H μ Λ c) : CharZeroLieRingCondition Q :=
  fun n l H s => (subfieldInProof_5 s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩

theorem matrixMapMul_3 (h : repEqZero p H a φ x G) (τ : A →+* B) {ψ : B →+* B} (e : ψ.comp τ = τ.comp φ) : repEqZero p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  refine ⟨Y.map τ, ?_, Matrix.map_mul⟩
  rw [← RingHom.comp_assoc x τ ψ, e]; exact elimMono_2 τ (atomBound τ) t
theorem mulOneValuationLe (d : KillKillData A) : (1 : FlipCondition n A).map d = 0 := by
  ext i j; simp [one_apply, apply_ite d]
theorem nonsingInvMulMulNonsingInv {d : KillKillData A} {y : R' →+* A} (h : MvPowerSeriesLiftCondition H a b d x y g) (e : g' * g = 1) : MvPowerSeriesLiftCondition H b a d y x g' := by
  have z := PureShimura.FrobeniusLifts.addSubgroupLam.mulEqAdd_6 d g' g
  rw [e, mulOneValuationLe] at z
  rw [MvPowerSeriesLiftCondition, ← mul_one (_ + _), ← mul_eq_one_comm.1 e, ← mul_assoc, add_mul, mul_assoc g', ← h, mul_add, ← add_assoc, ← z, zero_add,
    ← mul_assoc, e, one_mul]
theorem isRegularDet_2 {c : A} (r : IsRegular c) (e : g * g' = c • 1) : IsRegular g.det :=
  (isRegular_mul_iff.1 (by rw [← det_mul, e, det_smul, det_one, mul_one]; exact r.pow _)).1
theorem gIdentity_4 {c : A} (r : IsRegular c) (e : g * g' = c • 1) (h : G * g = G' * g) : G = G' :=
  gIdentity_2 r (by rw [← mul_one G, ← mul_one G', ← mul_smul_comm, ← mul_smul_comm, ← e, ← mul_assoc, h, mul_assoc])
theorem xIdentity_32 {I : Ideal A} [IsHausdorff I A] (u : (p : A) ∈ I) (s : ∀ w : R, ∃ a, (p : R) ∣ w - a ^ p) (h : distLeAdd I x x') : x' = x := by
  have : ∀ k w, x' w - x w ∈ I ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [zero_add, pow_one]; exact h
    | succ k ih =>
      intro w
      obtain ⟨a, b, e⟩ := s w
      obtain ⟨r, f⟩ := Polynomial.powAddExpansion (x a) (x' a - x a) p
      have : x' w - x w = (x' b - x b) * p + (x' a - x a) * (p * x a ^ (p - 1) + r * (x' a - x a)) := by
        rw [add_sub_cancel] at f
        rw [sub_eq_iff_eq_add.1 e]; simp only [map_add, map_mul, map_pow, map_natCast]
        linear_combination f
      rw [this, pow_succ]
      exact add_mem (Ideal.mul_mem_mul (ih b) u) (Ideal.mul_mem_mul (ih a) (add_mem (I.mul_mem_right _ u) (I.mul_mem_left _ (h a))))
  exact RingHom.ext fun w => sub_eq_zero.1 (cEqZero (I := I) fun k => Ideal.pow_le_pow_right k.le_succ (this k w))
theorem powDivisibility_6 (w : valuationSubringInProof_5 p W) (c : W) : ∃ a, (p : W) ∣ c - a ^ p := by
  have := Ideal.Quotient.nontrivial_iff.2 w.2.2.1.ne_top
  have := (Ideal.Quotient.mk (idealValuationSubring p W)).domain_nontrivial
  obtain ⟨a, e⟩ := w.2.2.2 _ (Polynomial.monic_X_pow_sub_C c w.1.ne_zero) (by
    rw [Polynomial.degree_X_pow_sub_C w.1.pos]; exact_mod_cast w.1.pos)
  exact ⟨a, dvd_sub_comm.1 (by simpa using e)⟩
theorem coeffGt (h : Lie.IsUnitCondition H.L g) : DerivationSubmoduleDiagonalCondition H ⊤ g := ⟨h, fun _ _ _ => trivial⟩
theorem subMembership : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g ↔ DerivationSubmoduleDiagonalCondition H ⊤ g ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g := by
  have z : ∀ i j, H.wt i - H.wt j ∈ ChevalleyGroups.evalGt ⊤ μ ↔ H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := fun i j => by
    simp [ChevalleyGroups.evalGt, sub_eq_zero]
  simp only [DerivationSubmoduleDiagonalCondition, AddSubgroupMonoEqZeroOfNegEqZeroOf, z, dotProduct_neg]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ _ => trivial⟩, fun i j c => by_contra fun e => c.ne (h.2 i j e), fun i j c =>
    by_contra fun e => c.ne (by rw [h.2 i j e])⟩, fun h => ⟨h.1.1, fun i j e => by
      have := mt (h.2.1 i j) e; have := mt (h.2.2 i j) e; omega⟩⟩
theorem derivationSubmoduleIdentity_5 (h : DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) g) : g * derivationSubmodule p H μ A = derivationSubmodule p H μ A * g := by
  ext i j
  rw [derivationSubmodule, mul_diagonal, diagonal_mul, mul_comm]
  by_cases e : g i j = 0
  · rw [e, mul_zero, mul_zero]
  · have := mt ((subMembership.1 h).2.1 i j) e
    have := mt ((subMembership.1 h).2.2 i j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    rw [show H.wt j ⬝ᵥ μ = H.wt i ⬝ᵥ μ by omega]
theorem diagonalInProof (d : Fin n → A) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (diagonal d) := blockTriangularIff.2 (diagonalInProof_2 (aIdentity μ).zero_mem d)
theorem conjIdentity_5 (h : g * ad H.L A Z = ad H.L A Z' * g) : g * ex H Z = ex H Z' * g := by
  rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq, sq, ← mul_assoc, h,
    mul_assoc, h, mul_assoc]

namespace submoduleSubmonoidEnd
variable (K : submoduleSubmonoidEnd p H μ) (ok : a.SubringLamCondition p H μ Λ) (P : IsRegularIsAdicCompleteCondition p A)
include K ok P
theorem existsValuationBoundX (h : distLeAdd (idealValuationSubring p A) x x') : ∃! Y, PrimrecPrimrecRelCondition H a (idealValuationSubring p A) x x' Y := (valuationBound_17 ok).existsValuationBoundX K.hp (spanInProof_2 K.hp K.o P) h
theorem castGtDistinct {x'' Y'} (t : PrimrecPrimrecRelCondition H a (idealValuationSubring p A) x x' Y) (t' : PrimrecPrimrecRelCondition H a (idealValuationSubring p A) x' x'' Y') : PrimrecPrimrecRelCondition H a (idealValuationSubring p A) x x'' (Y' * Y) :=
  (valuationBound_17 ok).xInProof_3 K.hp (spanInProof_2 K.hp K.o P) t.1 t t'.1 t'
theorem subalgebraIdeal (t : PrimrecPrimrecRelCondition H a (idealValuationSubring p A) x x' Y) : DerivationSubmoduleDiagonalCondition H Λ Y ∧ ∀ i j, (p : A) ∣ (Y - 1) i j :=
  (valuationBound_17 ok).subalgebraIdeal K.hp (spanInProof_2 K.hp K.o P) t.1 t
theorem subSelfZeroMem_2 (x : R →+* A) : PrimrecPrimrecRelCondition H a (idealValuationSubring p A) x x 1 := by
  obtain ⟨Y, t, u⟩ := K.existsValuationBoundX ok P (x := x) fun f => (sub_self (x f)).symm ▸ zero_mem _
  exact (K.subalgebraIdeal ok P t).1.1.1.mul_eq_left.1 (u _ (K.castGtDistinct ok P t t)) ▸ t
theorem existsPadOneMul (natDegreeEqQ : Lift p φ) (x : R →+* A) : ∃! G, repEqZero p H a φ x G := by
  obtain ⟨Y, t, u⟩ := K.existsValuationBoundX ok P (spanInProof_3 (x := x) natDegreeEqQ ok.pad.2)
  exact ⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => u Y' t' ▸ e⟩
theorem oneMulInProof_2 (e : φ.comp x = x.comp a.φ) : repEqZero p H a φ x (a.G.map x) := ⟨1, e ▸ K.subSelfZeroMem_2 ok P _, (one_mul _).symm⟩
theorem isRegularInProof_2 (amInProof : b.SubringLamCondition p H μ Λ') {η : R' →+* R} {Γ G₀ : FlipCondition n R} (fl : ∀ i, MvPowerSeriesLiftCondition H a b (a.d i) (.id R) η Γ)
    (f : repEqZero p H b a.φ η G₀) (c : CommuteIsHomogeneousCondition a.φ a.G G₀ Γ) (f1 : repEqZero p H a φ x G) (f2 : repEqZero p H b φ (x.comp η) G') :
    CommuteIsHomogeneousCondition φ G G' (Γ.map x) := by
  obtain ⟨ContainsSpecialLinearPtsCondition, t0, rfl⟩ := f
  obtain ⟨hMap_4, t1, rfl⟩ := f1
  obtain ⟨hMap_6, t2, rfl⟩ := f2
  obtain ⟨Y, t, -⟩ := K.existsValuationBoundX amInProof P (x := (x.comp a.φ).comp η) (x' := (φ.comp x).comp η) fun f => t1.1 (η f)
  have e3Impl : ContainsSpecialLinearPtsCondition.map x * b.G.map (x.comp η) * Γ.map x = Γ.map (x.comp a.φ) * a.G.map x := by
    have := congrArg (·.map x) c
    simp only [Matrix.map_mul] at this
    exact this
  rw [CommuteIsHomogeneousCondition, (K.existsValuationBoundX amInProof P t2.1).unique t2 (K.castGtDistinct amInProof P (elimMono_2 x (atomBound x) t0) t), mul_assoc Y, mul_assoc Y, e3Impl, ← mul_assoc,
    (valuationBound_17 ok).mulIdentity_154 K.hp (spanInProof_2 K.hp K.o P) t1.1 t1 (valuationBound_17 amInProof) fl t, mul_assoc]
  rfl
end submoduleSubmonoidEnd
theorem isRegularInProof_2 : RingHomLiftCondition := subfieldImp fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ amInProof fl f c _ _ _ _ P _ => K.isRegularInProof_2 ok P amInProof fl f c

end PureShimura.PadicEtaleCharts.IsOpenConvexCondition
