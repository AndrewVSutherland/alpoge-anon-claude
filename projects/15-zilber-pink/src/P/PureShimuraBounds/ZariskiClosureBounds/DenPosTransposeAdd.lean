import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SubalgebraIdentity
import P.PureShimuraBounds.ZariskiClosureBounds.ExplicitInequalities
import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.ZariskiClosureBounds.AddNotMemInsert
import P.PureShimuraBounds.ZariskiClosureBounds.ToLinAlgEquivIsSimpleModule

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.W.idealMvPowerSeries
open Matrix PureShimura PureShimura.L PureShimura.FixedLocusForms.subInProof_13 AckLeAckLtAckRightTheory Submodule
open PureShimura.W (TrdegOverCondition_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition)

variable {R N k l : ℕ} {a b c : Type} {M M' : Matrix a b ℚ} {q : ℚ}
theorem valuationBound_10 (i k R : ℕ) : finrankEqSubmodule^[k + i] R = finrankEqSubmodule^[i] (finrankEqSubmodule^[k] R) := by rw [add_comm, Function.iterate_add_apply]
theorem matrixGt_24 (h : IsAlgebraicSubringCondition N q) : IsAlgebraicSubringCondition N (q : ℂ) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans (by rw [k.2.2.2, map_zero])⟩
def Q (R k : ℕ) (M : Matrix a b ℚ) : Prop := subalgebraInProof_3 (finrankEqSubmodule^[k] R) M
theorem Q.mono (h : Q R k M) (e : k ≤ l := by omega) : Q R l M := fun i j => subringMono (h i j) (powBoundInProof_27 e R)
theorem Q.algebraicIndependentEqZero (h : Q R k M) : Q R k Mᵀ := fun i j => h j i
section
variable (denIsIntegral : K.IsIntegralFactorialCondition)
include denIsIntegral
theorem primeLogbPrime (h : IsAlgebraicSubringCondition N q) : ⌈q⌉₊ ≤ N := Nat.ceil_le.2 (by
  have : (q.num : ℚ) ≤ N := by exact_mod_cast (le_abs_self _).trans ((denIsIntegral N _ (matrixGt_24 h)).2.2.2.2.2.2 q rfl).2
  rw [← q.num_div_den, div_le_iff₀ (Nat.cast_pos.2 q.den_pos)]
  exact this.trans (le_mul_of_one_le_right N.cast_nonneg (Nat.one_le_cast.2 q.den_pos)))
theorem den {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℚ} (h : subalgebraInProof_3 N M) : DenMatrixCondition N.factorial M :=
  ⟨_, N.factorial_pos, le_rfl, fun i j => Nat.dvd_factorial (M i j).den_pos ((denIsIntegral N _ (matrixGt_24 (h i j))).2.2.2.2.2.2 _ rfl).1⟩
end
variable (g : ContainsSpecialLinearImpl R)
include g
theorem starIdentity (k : ℕ) : 2 ≤ finrankEqSubmodule^[k] R := le_trans (le_trans (by norm_num) g) (xLePow_2 k R)
theorem mvPolynomialPolynomial_3 {z : ℤ} (h : |z| ≤ 1) : IsAlgebraicSubringCondition (finrankEqSubmodule^[k] R) (z : ℚ) := have := starIdentity g k; subringInProof_14 (by omega) (by omega)
theorem Q.matrixAckMembership (h : Q R k M) (e : k ≤ 16384 := by omega) : subalgebraInProof_3 (A 1 R) M := fun i j => subringMono (h i j) (powBoundUnfold g e)
theorem Q.add (h : Q R k M) (h' : Q R k M') : Q R (k + 4) (M + M') := fun i j => valuationBound_10 4 k R ▸ subringCard_3 (h i j) (h' i j) (starIdentity g k)
theorem Q.smul (p : IsAlgebraicSubringCondition (finrankEqSubmodule^[k] R) q) (h : Q R k M) : Q R (k + 4) (q • M) := fun i j => valuationBound_10 4 k R ▸ subringCard_2 p (h i j) (starIdentity g k)
theorem Q.ackMembership [DecidableEq a] (z : ℤ) (h : |z| ≤ 1) : Q R k (z • 1 : Matrix a a ℚ) := fun i j => by
  rw [Matrix.smul_apply, one_apply]
  split_ifs
  exacts [by simpa using mvPolynomialPolynomial_3 g h, by simpa using mvPolynomialPolynomial_3 g (z := 0) (by simp)]
theorem smImpl [Fintype b] (n : Fintype.card b ≤ R) {u v : b → ℚ} (p : ∀ i, IsAlgebraicSubringCondition (finrankEqSubmodule^[k] R) (u i)) (r : ∀ i, IsAlgebraicSubringCondition (finrankEqSubmodule^[k] R) (v i)) :
    IsAlgebraicSubringCondition (finrankEqSubmodule^[k + 8] R) (∑ i, u i * v i) :=
  valuationBound_10 4 (k + 4) R ▸ sumMembership_3 (n.trans (xLePow_2 _ R)) fun i _ => valuationBound_10 4 k R ▸ subringCard_2 (p i) (r i) (starIdentity g k)
theorem Q.mul [Fintype b] (n : Fintype.card b ≤ R) {C : Matrix b c ℚ} (h : Q R k M) (h' : Q R k C) : Q R (k + 8) (M * C) :=
  fun i j => smImpl g n (h i) (h' · j)
section
variable [Fintype a] [DecidableEq a] (n : Fintype.card a ≤ R) {M : Matrix a a ℚ} (h : Q R k M)
include n h
theorem Q.det : IsAlgebraicSubringCondition (finrankEqSubmodule^[k + 12] R) M.det := by
  rw [det_apply', valuationBound_10 4 (k + 8)]
  refine sumMembership_3 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (n.trans (Nat.le_add_right R 2))).trans ((Nat.factorial_le_pow _).trans (powBoundInProof_27 (by omega : 1 ≤ k + 8) R))
  · rw [valuationBound_10 4 (k + 4)]
    exact subringCard_2 (mvPolynomialPolynomial_3 g (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; rfl)) (valuationBound_10 4 k R ▸ prodIffFilter (n.trans (xLePow_2 k R)) fun i _ => h _ i) (starIdentity g _)
theorem Q.fderivIdentity : Q R (k + 16) M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine Q.smul g (subringFderivIdentity (h.det g n)) fun x y => adjugate_apply M x y ▸ Q.det g n fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using mvPolynomialPolynomial_3 g (z := 1) le_rfl, by simpa using mvPolynomialPolynomial_3 g (z := 0) (by simp), h u v]
end
section
variable {n : ℕ} {L : LieLattice n} (s : MatrixDerivationCondition L R)
include s
theorem subringCastLe (i j l) : IsAlgebraicSubringCondition (finrankEqSubmodule^[k] R) (L.c i j l : ℚ) :=
  subringInProof_14 ((s.2 i j l).trans (Nat.cast_le.2 (xLePow_2 k R))) (one_le_two.trans (starIdentity g k))
theorem valueEqZero_159 {v : MatrixMvPolynomialCondition n ℚ} (h : ∀ i, IsAlgebraicSubringCondition (finrankEqSubmodule^[k] R) (v i)) : Q R (k + 8) (ad L ℚ v) := fun x y => by
  simpa [ad, Matrix.sum_apply] using smImpl g ((Fintype.card_fin n).trans_le s.1) h fun i => subringCastLe g s i x y
theorem cardFinTransLe_3 : Q R 12 (isKillingDistinct L ℚ) := fun i j => by
  have c := (Fintype.card_fin n).trans_le s.1
  have := sumMembership_3 (s := Finset.univ) (c.trans (xLePow_2 _ R)) fun x _ => smImpl (k := 0) g c (subringCastLe g s i x) (subringCastLe g s j · x)
  rw [← valuationBound_10] at this
  simpa [isKillingDistinct, trace, mul_apply] using this
end
variable {D H : Dt} {t : FlipCondition D.n ℚ} {φ ψ} {z : MatrixMvPolynomialCondition D.n ℝ}
omit g in
theorem elimIff_11 (tt : t * t = 1) {x : MatrixMvPolynomialCondition D.n ℚ} : isAdicCompleteIdeal x ∈ ZcImpl D t ↔ ∀ i : Option (Fin D.n),
    (i.elim (t + (-1 : ℤ) • 1) fun i => ad D.L ℚ (((1 : ℤ) • 1 + t)ᵀ i)) *ᵥ x = 0 := by
  have o : isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 := funext fun _ => Rat.cast_zero
  have e : ∀ u : MatrixMvPolynomialCondition D.n ℝ, matrixInProof_4 (1 + t) *ᵥ u = ∑ i, u i • isAdicCompleteIdeal ((1 + t)ᵀ i) := fun u => funext fun j => by
    simp [mulVec, dotProduct, matrixInProof_4, isAdicCompleteIdeal, mul_comm, -transpose_add]
  rw [Option.forall, one_smul, neg_one_zsmul]
  refine and_congr (by rw [matrixIdentity_8, injectiveInProof_34.eq_iff, Option.elim, add_mulVec, neg_mulVec, one_mulVec, add_neg_eq_zero])
    ⟨fun h i => injectiveInProof_34 ((matrixIdentityMapNegEq_2 _ _).symm.trans ((h _ ?_).trans o.symm)), fun h u p => ?_⟩
  · simpa [e, Pi.single_apply, -transpose_add] using xEqY_8 tt (Pi.single i 1)
  · have : ad D.L ℝ (matrixInProof_4 (1 + t) *ᵥ u) *ᵥ isAdicCompleteIdeal x = 0 := by
      rw [e, sumIdentity_2, sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => by
        rw [matrixMapSmulEq, smul_mulVec]; exact smul_eq_zero_of_right _ ((matrixIdentityMapNegEq_2 _ _).trans ((congrArg isAdicCompleteIdeal (h i)).trans o))
    rwa [matrixIdentity_101, matrixEqOne, add_mulVec, one_mulVec, p, ← two_smul ℝ u, matrixMapSmulEq, smul_mulVec, smul_eq_zero_iff_right two_ne_zero] at this
theorem logDetEqMax (denIsIntegral : K.IsIntegralFactorialCondition) (mvPolynomialInProof_15 : K.ContainsSpecialLinearCardCondition_4) (tt : t * t = 1) (s : MatrixDerivationCondition D.L R) (h : subalgebraInProof_3 R t) (W : ℕ) : span ℝ (ZsImpl D t W) ≤ span ℝ (ZsImpl D t (A 7 R)) := by
  have h0 : Q R 0 t := h
  obtain ⟨M, m1, prodEqMul⟩ : ∃ M : Option (Fin D.n) → FlipCondition D.n ℚ, (∀ i, subalgebraInProof_3 (A 1 R) (M i)) ∧ ∀ x, isAdicCompleteIdeal x ∈ ZcImpl D t ↔ ∀ i, M i *ᵥ x = 0 :=
    ⟨_, Option.forall.2 ⟨(h0.add g (Q.ackMembership g _ le_rfl)).matrixAckMembership g, fun i => (valueEqZero_159 g s (((Q.ackMembership g _ le_rfl).add g h0).algebraicIndependentEqZero i)).matrixAckMembership g⟩, fun _ => elimIff_11 tt⟩
  have u : ∀ x : MatrixMvPolynomialCondition D.n ℚ, (∀ l ∈ Set.range fun (p : _ × _) j => (M p.1 p.2 j : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ isAdicCompleteIdeal x ∈ ZcImpl D t := fun x => by
    simp only [prodEqMul, Set.forall_mem_range, Prod.forall, funext_iff, mulVec, dotProduct, Pi.zero_apply, ← Rat.cast_mul, ← Rat.cast_sum,
      Rat.cast_eq_zero]
  refine span_le.2 ?_
  rintro _ ⟨⟨v, rfl⟩, p, -⟩
  have := (mvPolynomialInProof_15 _ (A 1 R) _ (ValInvImpTheory.factorialBound g) (ValInvImpTheory.powIdentity_2 ((Fintype.card_fin _).trans_le s.1)) (Set.forall_mem_range.2 fun p j => matrixGt_24 (m1 p.1 p.2 j.1))).1
    (zeroLocusGt v) ((u _).2 p) fun i => Rat.den_intCast _
  refine (AddSubgroup.closure_le ((span ℝ (ZsImpl D t (A 7 R))).toAddSubgroup.comap ((Rat.castHom ℝ).toAddMonoidHom.compLeft _))).2
    ?_ this
  rintro x ⟨x1, x2Impl⟩
  refine subset_span ⟨⟨fun i => (x i).num, funext fun i => congrArg Rat.cast (Rat.coe_int_num_of_den_eq_one (x2Impl i).1)⟩, (u x).1 x1, ?_⟩
  have a : ∀ i, |isAdicCompleteIdeal x i| ≤ A 2 R := fun i => show |(x i : ℝ)| ≤ _ by exact_mod_cast (x2Impl i).2
  have b : ∀ i j, |isKillingDistinct D.L ℝ i j| ≤ (A 1 R + 1 : ℕ) := fun i j => by
    have := (denIsIntegral _ _ (matrixGt_24 ((cardFinTransLe_3 g s).matrixAckMembership g (by omega) i j))).1
    rw [Complex.norm_ratCast, ← Nat.cast_succ] at this
    rwa [← matrixIdentity_296]
  refine (neg_le_abs _).trans ((B.TopHidingTheory.constantCoeffEqAdd s.1 a fun i => B.TopHidingTheory.constantCoeffEqAdd s.1 (b i) a).trans ?_)
  exact_mod_cast ValInvImpTheory.up (ValInvImpTheory.evalGtIdentity g (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.evalGtIdentity g (ValInvImpTheory.up le_rfl) (ValInvImpTheory.evalGtIdentity g (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.evalGtIdentity (j := 2) g
    (ValInvImpTheory.ad g le_rfl (ValInvImpTheory.coeffEqSupport g (by decide))) le_rfl))))
theorem numMemSpan (denIsIntegral : K.IsIntegralFactorialCondition) (mvPolynomialInProof_15 : K.ContainsSpecialLinearCardCondition_4) (Y : MulNeZeroMapMulCondition D H t φ ψ z q) (tt : t * t = 1) (s : MatrixDerivationCondition D.L R) (s' : MatrixDerivationCondition H.L R) (h : subalgebraInProof_3 R t) (p : subalgebraInProof_3 R φ) :
    (IsAlgebraicSubringCondition (A 1 R) q ∧ q.num.natAbs ≤ A 1 R ∧ q.den ≤ A 1 R ∧ ⌈q⌉₊ ≤ A 1 R ∧ ⌈q⁻¹⌉₊ ≤ A 1 R) ∧ subalgebraInProof_3 (A 1 R) ψ ∧
      (DenMatrixCondition (A 2 R) t ∧ DenMatrixCondition (A 2 R) φ ∧ DenMatrixCondition (A 2 R) (φ * ψ)) ∧ z ∈ span ℝ (ZsImpl D t (A 7 R)) := by
  have p0 : Q R 0 φ := p
  have c := (Fintype.card_fin _).trans_le s.1
  have c' := (Fintype.card_fin _).trans_le s'.1
  have d := detNeZero (R := ℚ) H.mem
  have k1Impl := p0.algebraicIndependentEqZero.mono.mul g c (cardFinTransLe_3 g s)
  have k2Impl := Y.k ▸ k1Impl.mul g c p0.mono
  have e : ψ = (q • isKillingDistinct H.L ℚ)⁻¹ * (φᵀ * isKillingDistinct D.L ℚ) := by
    rw [← Y.p, nonsing_inv_mul_cancel_left _ _ (by rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ Y.q0.ne') d).isUnit)]
  have k3 := e ▸ (k2Impl.fderivIdentity g c').mul g c' k1Impl.mono
  have k4 := ((k2Impl.mul g c' ((cardFinTransLe_3 g s').fderivIdentity g c')).matrixAckMembership g) ⟨0, FixedLocusForms.Bc.valuationIdentity_7 Y.S.hom.1⟩ ⟨0, FixedLocusForms.Bc.valuationIdentity_7 Y.S.hom.1⟩
  rw [smul_mul_assoc, mul_nonsing_inv _ d.isUnit, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at k4
  have k5 := (denIsIntegral _ _ (matrixGt_24 k4)).2.2.2.2.2.2 q rfl
  have f := fun {m n} {M : Matrix (Fin m) (Fin n) ℚ} (h : subalgebraInProof_3 (A 1 R) M) => FixedLocusForms.Bc.impDenIdentity (den denIsIntegral h) (ValInvImpTheory.traceEqZero g le_rfl)
  exact ⟨⟨k4, by have := k5.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, k5.1, primeLogbPrime denIsIntegral k4, primeLogbPrime denIsIntegral (subringFderivIdentity k4)⟩, k3.matrixAckMembership g,
    ⟨f (Q.matrixAckMembership (k := 0) g h), f (p0.matrixAckMembership g), f ((p0.mono.mul g c' k3).matrixAckMembership g)⟩, Y.logDetEqMax.elim fun W => (logDetEqMax g denIsIntegral mvPolynomialInProof_15 tt s h W ·)⟩
theorem baseCondition (s₀ : IsStarProjectionCondition D) (s : MatrixDerivationCondition D.L R) (c : ∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) (d : DenMatrixCondition (A 2 R) t) : ∃ c ≤ A 12 R, ∀ D' ι N X, PrimeMatrixCondition D D' ι N X →
    ∃ t', t' * ι = ι * t ∧ (∀ ω ∈ TrdegOverCondition_2 D', ω * t' = t' * ω) ∧ DenMatrixCondition ((N + 2) ^ c) t' :=
  (W.ext s₀ c s.2 d).imp fun _ h => ⟨h.1.trans (by
    have := s.1
    have := le_refl R
    have := le_refl (A 2 R)
    unfold wbImpl
    repeat' first | exact ValInvImpTheory.powIdentity_2 ‹_› | exact ValInvImpTheory.up ‹_› | exact ValInvImpTheory.coeffEqSupport g (by decide) | with_reducible first | apply ValInvImpTheory.ad g | apply ValInvImpTheory.evalGtIdentity g | apply ValInvImpTheory.finrankEqSubmodule g | apply ValInvImpTheory.traceEqZero g), h.2⟩

end PureShimuraBounds.W.idealMvPowerSeries
