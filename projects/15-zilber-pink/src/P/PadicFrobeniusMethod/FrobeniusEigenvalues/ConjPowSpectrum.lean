import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PiExtMulVecSub
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.FlipClosedCondition.K
open Matrix Polynomial PureShimura.L
open Lie (colIdentity IsUnitCondition)
open NormedSpace (exp)
open PadicPlaces (addSubmonoidInProof intermediateFieldMatrix)
open SpecialPointFrobenius (submoduleMatrix_2 One)
variable {D : Dt} {μ : MatrixMvPolynomialCondition D.n ℂ} {n k d : ℕ} {R : FlipCondition d (addSubmonoidInProof D.n ℂ)} {inrGt : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition d ℂ} {P P' W W' : FlipCondition D.n ℂ}

def fderivEqAdd (R : FlipCondition d (addSubmonoidInProof n ℂ)) (g : FlipCondition n ℂ) : ℕ ⊕ ℕ → ℂ := Sum.elim (fun j => (g ^ j).trace) fun j => (R.map (polynomialEqMvPolynomial · g) ^ j).trace
def polynomialMvPolynomial_6 (J : Fin d → Fin k → Fin n) : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ :=
  Sum.elim (fun j => ∑ i, .X i ^ j) fun j => ∑ s, (∏ l, .X (J s l)) ^ j
def rel (T : Set (Fin n → ℤ)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  .span {f | ∃ m m' : Fin n → ℕ, (fun i => (m i : ℤ) - m' i) ∈ T ∧ f = ∏ i, .X i ^ m i - ∏ i, .X i ^ m' i}
theorem evalIdentity_377 (R : FlipCondition d (addSubmonoidInProof n ℂ)) (F : MvPolynomial (ℕ ⊕ ℕ) ℂ) : ∃ Q, ∀ g, polynomialEqMvPolynomial Q g = F.eval (fderivEqAdd R g) :=
  have k : ∀ {d} (M : FlipCondition d (addSubmonoidInProof n ℂ)) g (j : ℕ), polynomialEqMvPolynomial (M ^ j).trace g = (M.map (polynomialEqMvPolynomial · g) ^ j).trace := fun M g j =>
    (AddMonoidHom.map_trace (MvPolynomial.eval _) _).trans (congrArg trace (map_pow (RingHom.mapMatrix _) M j))
  ⟨F.aeval (Sum.elim (fun j => (of (fun a b => .X (a, b)) ^ j).trace) fun j => (R ^ j).trace), fun g =>
    (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval _) F).trans (congrArg (F.eval ·) (funext (Sum.forall.2
      ⟨fun j => (k _ g j).trans (congrArg (fun M : FlipCondition n ℂ => (M ^ j).trace) (Matrix.ext fun _ _ => by simp [polynomialEqMvPolynomial])), k R g⟩)))⟩
theorem residueIdentityIdentity {A : FlipCondition n ℂ} {B : FlipCondition d ℂ} {G : Matrix (Fin n) (Fin d) ℂ} (h : A * G = G * B) (z : ℂ) : residueIdentity A z * G = G * residueIdentity B z := by
  simp only [residueIdentity, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, powIdentity_154 h, h,
    Matrix.one_mul, Matrix.mul_one]
theorem residueIdentityIdentity_3 (A : FlipCondition n ℂ) (z : ℂ) : residueIdentity (-A) z = residueIdentity A z⁻¹ := by
  simp only [residueIdentity, neg_sq, inv_inv, sub_neg_eq_add, ← sub_eq_add_neg, add_right_comm]

section
variable (r : subsemiringMvPolynomial D.L μ k R inrGt)
include r
theorem dualIdentity_2 : R.map (polynomialEqMvPolynomial · 1) = 1 := by simpa only [valueEqZero, map_zero, NormedSpace.exp_zero] using r.ex 0
theorem mulIdentity_1089 (m : W ∈ submonoidInProof_4 D.L) (m' : W' ∈ submonoidInProof_4 D.L) (w : W * W' = 1) {g : FlipCondition D.n ℂ} (a : g ∈ submonoidInProof_4 D.L) : fderivEqAdd R (W' * g * W) = fderivEqAdd R g := by
  have k : ∀ {d} {W W' : FlipCondition d ℂ}, W * W' = 1 → ∀ g (j : ℕ), ((W' * g * W) ^ j).trace = (g ^ j).trace := fun w g j =>
    (congrArg trace (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ g j)).trans
      ((trace_mul_cycle _ _ _).trans (congrArg trace ((congrArg (· * _) w).trans (one_mul _))))
  refine funext (Sum.forall.2 ⟨k w g, fun j => ?_⟩)
  rw [fderivEqAdd, r.mul _ (mul_mem m' a), r.mul _ m']
  exact k ((r.mul _ m _).symm.trans (w ▸ dualIdentity_2 r)) _ j
variable (u : P' * P = 1) {g : MatrixMvPolynomialCondition D.n ℂ} (m : P * diagonal g * P' ∈ submonoidInProof_4 D.L)
include u m
theorem mulEqDiagonal_2 : ∃ (S S' : FlipCondition d ℂ) (J : Fin d → Fin k → Fin D.n), S' * S = 1 ∧
    R.map (polynomialEqMvPolynomial · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S' ∧
    ∀ s, MvPolynomial.eval g (polynomialMvPolynomial_6 J s) = fderivEqAdd R (P * diagonal g * P') s := by
  obtain ⟨S, S', b, v, e, f⟩ := wittVector_3 (s := Finset.univ.image fun J : Fin k → Fin D.n => ∏ l, g (J l)) ((r.wt P P' g 0 _ 0 u m
    (valueEqZero.trans (map_zero (ringHomEqSupport u)).symm) fun J => (eval_prod _ _ _).trans ((Finset.prod_eq_zero (Finset.mem_image_of_mem _
      (Finset.mem_univ J)) (by simp [eval_prod])).trans (by simp))).trans (map_zero inrGt))
  choose J _ hJImpl using fun s => Finset.mem_image.1 (f s)
  obtain rfl := funext hJImpl
  refine ⟨S, S', J, v, e, Sum.forall.2 ⟨fun j => ?_, fun j => ?_⟩⟩ <;> simp [fderivEqAdd, polynomialMvPolynomial_6, e, diagonalIdentity u, diagonalIdentity v, diagonalEqSum_2 u, diagonalEqSum_2 v]
theorem subalgebraGt {S S' : FlipCondition d ℂ} {J : Fin d → Fin k → Fin D.n} (v : S' * S = 1)
    (e : R.map (polynomialEqMvPolynomial · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S') {w : MatrixMvPolynomialCondition D.n ℤ} {h : MatrixMvPolynomialCondition D.n ℂ}
    (a : ad D.L ℂ h = P * diagonal (fun i => (w i : ℂ)) * P') (f : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i →
      ∏ i, Complex.exp (w i) ^ m i = ∏ i, Complex.exp (w i) ^ m' i) :
    (k : ℂ) ∈ spectrum ℂ (inrGt h) ↔ ∃ s, ∏ l, Complex.exp (w (J s l)) = Complex.exp k := by
  have finiteTypeEqSpec : (fun J : Fin k → Fin D.n => ∑ l, (w (J l) : ℂ)).FactorsThrough fun J => ∏ l, g (J l) := fun J J' e => by
    have := (optionEquivLeftEqZero J).trans ((f _ _ ((optionEquivLeftEqZero J).symm.trans (e.trans (optionEquivLeftEqZero J')))).trans (optionEquivLeftEqZero J').symm)
    simp only [← Complex.exp_sum, ← Int.cast_sum] at this ⊢
    rw [injectiveGtExp this]
  obtain ⟨q, hq⟩ := mvPolynomialEqEval_4 .univ (fun J : Fin k → Fin D.n => ∏ l, g (J l)) 
    (Function.extend (fun J : Fin k → Fin D.n => ∏ l, g (J l)) (fun J => ∑ l, (w (J l) : ℂ)) 0)
  replace hq := fun J => (hq J (Finset.mem_univ J)).trans (finiteTypeEqSpec.extend_apply _ J)
  rw [← r.wt P P' g _ q h u m a hq, e, aevalEqDiagonal v, spectrumEqRange v]
  simp only [hq, ← Complex.exp_sum, ← Int.cast_sum, ← Int.cast_natCast (R := ℂ) k]
  exact exists_congr fun s => ⟨congrArg _, fun e => congrArg _ (injectiveGtExp e)⟩
theorem centerInvariant (a : MvPolynomialIdealCondition D.L μ) {N : ℕ} (t : ∀ m m' : Fin D.n → ℕ, (∏ i, g i ^ m i) ^ N = (∏ i, g i ^ m' i) ^ N →
    ∏ i, g i ^ m i = ∏ i, g i ^ m' i) : ∃ J : Fin d → Fin k → Fin D.n,
    (∀ s, MvPolynomial.eval g (polynomialMvPolynomial_6 J s) = fderivEqAdd R (P * diagonal g * P') s) ∧ ∀ x : MatrixMvPolynomialCondition D.n ℂ, (∀ m m' : Fin D.n → ℕ,
      ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∏ i, x i ^ m i = ∏ i, x i ^ m' i) →
      (∀ s, MvPolynomial.eval x (polynomialMvPolynomial_6 J s) = fderivEqAdd R (exp (ad D.L ℂ μ)) s) → ∃ h, numberFieldHeight (colIdentity D.L ℂ) μ h ∧ ∀ W W' Q,
        (∀ i, polynomialEqMvPolynomial Q (W * ((P * diagonal g * P') ^ N) ^ i * W') = 0) → ∀ z, z ≠ 0 → polynomialEqMvPolynomial Q (W * residueIdentity (ad D.L ℂ h) z * W') = 0 := by
  obtain ⟨S, S', J, v, e, f⟩ := mulEqDiagonal_2 r u m
  refine ⟨J, f, fun x b c => ?_⟩
  obtain ⟨P₀, spanUniv_36, w, u₀, e₀, w1Impl⟩ := mulEqDiagonal_8 a
  have m₀ := expMemSubmonoid μ
  rw [e₀, expEqDiagonal u₀] at m₀ c
  obtain ⟨S₀, S₀', J₀, v₀, e₁, f₀⟩ := mulEqDiagonal_2 r u₀ m₀
  obtain ⟨p1, p2⟩ := primrecGtRange (a := x) (b := fun i => Complex.exp (w i)) fun j => by simpa [polynomialMvPolynomial_6] using (c (.inl j)).trans (f₀ _).symm
  choose π hπ using p2
  obtain rfl := funext hπ
  have z : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∑ i, m i * w (π i) = ∑ i, m' i * w (π i) := fun m m' k =>
    injectiveGtExp (by simpa only [Int.cast_sum, Complex.exp_sum, Int.cast_mul, Int.cast_natCast, Complex.exp_nat_mul] using b m m' k)
  obtain ⟨h, submoduleGt_4⟩ := tor u (c := fun i => w (π i)) (withLpEqStar m).1 fun i j l k => by
    have := z (Pi.single i 1 + Pi.single j 1) (Pi.single l 1) (by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simpa [Pi.single_apply] using k)
    exact_mod_cast (by simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using this : w (π i) + w (π j) = w (π l))
  refine ⟨h, r.top.2 h ?_ ?_ ((subalgebraGt r u m v e submoduleGt_4.symm b).2 ?_), fun W W' Q k y y0Impl => ?_⟩
  · rw [MvPolynomialIdealCondition, ← submoduleGt_4, diagonalIdentity u]
    exact congrArg (ringHomEqSupport u) (funext fun i => by rcases w1Impl (π i) with e | e | e <;> norm_num [e])
  · rw [← submoduleGt_4, e₀, diagonalIdentity u, diagonalIdentity u₀, diagonalEqSum_2 u, diagonalEqSum_2 u₀]
    simpa only [injectiveGtExp.extend_apply, Pi.pow_apply] using p1 (Function.extend (fun i : ℤ => Complex.exp i) (fun i => (i : ℂ) ^ 2) 0)
  · obtain ⟨s, e⟩ := (subalgebraGt r u₀ m₀ v₀ e₁ e₀ fun _ _ => id).1 r.top.1
    exact e ▸ (primrecGtRange (a := fun s => ∏ l, Complex.exp (w (J₀ s l))) (b := fun s => ∏ l, Complex.exp (w (π (J s l)))) fun j => by
      simpa [polynomialMvPolynomial_6] using (f₀ (.inr j)).trans (c _).symm).2 s
  have : residueIdentity (ad D.L ℂ h) y = P * diagonal (fun i => Complex.exp (w (π i) * Complex.log y)) * P' := by
    rw [← submoduleGt_4, show P * _ * P' = ringHomEqSupport u fun i => w (π i) from rfl, residueIdentity, ← map_one (ringHomEqSupport u)]
    simp only [← map_pow, ← map_add, ← map_sub, ← map_smul]
    exact congrArg (ringHomEqSupport u) (funext fun i => by
      rcases w1Impl (π i) with e | e | e <;> simp [e, Complex.exp_neg, Complex.exp_log y0Impl] <;> ring)
  rw [this, ← mul_assoc, ← mul_assoc, mul_assoc _ P']
  refine isGaloisLeFinrank (b := g ^ N) (fun m m' k => ?_) fun j => by
    simp only [diagonalIdentity u] at k; simpa only [mul_assoc, polynomialEqMvPolynomial] using k j
  simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, ← mul_assoc, ← Finset.sum_mul]
  exact_mod_cast congrArg (fun i : ℤ => Complex.exp (i * Complex.log y)) (z m m' (t m m' (by
    simpa only [← Finset.prod_pow, Pi.pow_apply, pow_right_comm _ N] using k)))
end

def matrixMvPolynomial {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) : FlipCondition n ℤ_[p] →+* FlipCondition n ℂ := (j.comp PadicInt.Coe.ringHom).mapMatrix
theorem mapMatrixInProof {A : Type} [CommRing A] (φ : A →+* ℂ) {L : LieLattice n} {L' : LieLattice d} {g : Matrix (Fin d) (Fin n) A}
    (h : ∀ x, g * ad L A x = ad L' A (g *ᵥ x) * g) (x : MatrixMvPolynomialCondition n ℂ) : g.map φ * ad L ℂ x = ad L' ℂ (g.map φ *ᵥ x) * g.map φ := by
  rw [← Finset.univ_sum_single x, mulVec_sum, sumIdentity_2, sumIdentity_2, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul', mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simpa [ad, Matrix.mul_apply, Matrix.sum_apply, Pi.single_apply] using congrArg φ (congrFun₂ (h (Pi.single i 1)) a b)

theorem evalIdentity_19 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (F : MvPolynomial σ ℂ) :
    (F.aeval f).eval x = F.eval fun s => (f s).eval x := MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) F
theorem mapMatrixFin {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) {a : FlipCondition D.n ℤ_[p]} (h : IsUnitCondition D.L a) : IsUnitCondition D.L (monotoneAffineHeight j a) :=
  show IsUnitCondition D.L (matrixMvPolynomial j a) from ⟨h.1.map _, mapMatrixInProof _ h.2⟩
theorem ht1Impl : SubalgebraPrimeCondition_5 := fun fin ty oneLtValuation tan fpImpl ex rep inr cls denseInProof_3 S canonicalHeights_5 cardLeOfAddLeRight D selImpl r₀ _ r2 y k smImpl hk l fl symInProof => by
  classical
  obtain ⟨c, r, k₁, tendstoGtAtTop, f1, canonicalHeights_5⟩ := canonicalHeights_5 D selImpl r₀ r2 y k smImpl hk
  obtain ⟨p, hMulEqDvd, j, θ, ε, -, h1, h2⟩ := cardLeOfAddLeRight D selImpl y k hk 1 one_pos
  obtain ⟨-, E, f2, hE⟩ := fin D _ k y hk (p ^ 2) (pow_pos hMulEqDvd.1.pos 2)
  obtain ⟨ρ, a1, a2⟩ := denseInProof_3 D _ k y p hk
  obtain ⟨ρ', a3, -⟩ := denseInProof_3 D _ k y l hk
  have pairIdentity := hk.2.1
  have c0 := derivationInProof_5 ((ex D).2.1 y hk.1).2
  obtain ⟨μ, e, continuousLinearMapInProof, sg⟩ : ∃ μ, ε • Complex.I • comapIdentity D.y₀ = μ ∧ MvPolynomialIdealCondition D.L μ ∧ (μ = evalGtIdentity D.y₀ ∨ -μ = evalGtIdentity D.y₀) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨_, by simp [evalGtIdentity], mulGtImp (rootSmulPow D.mem), .inr (neg_neg _)⟩, ⟨_, by simp [evalGtIdentity], rootSmulPow D.mem, .inl rfl⟩]
  rw [e] at h1
  suffices ∃ h, numberFieldHeight (colIdentity D.L ℂ) μ h ∧ ∀ Q, (∀ σ a, submoduleMatrix_2 k σ → intermediateFieldMatrix (S.C D) σ y y a → polynomialEqMvPolynomial Q (monotoneAffineHeight symInProof a) = 0) → ∀ z, z ≠ 0 →
      polynomialEqMvPolynomial Q (residueIdentity (ad D.L ℂ h) z) = 0 from let ⟨h, a, b⟩ := this; sg.elim (fun e => ⟨h, c0.trans (e ▸ a), b⟩) fun e =>
    ⟨-h, c0.trans (e ▸ colIdentity_14 a), fun Q q z z0 => by rw [matrixMapNegEq, residueIdentityIdentity_3]; exact b Q q _ (inv_ne_zero z0)⟩
  obtain ⟨κ, d, R, inrGt, residueEqZero⟩ := rep D μ continuousLinearMapInProof
  by_contra valuationSubringInProof_2
  choose F hcoordEach NumberFieldLamCondition using fun τ : Set (Fin D.n → ℤ) × (Fin d → Fin κ → Fin D.n) => show ∃ F : MvPolynomial _ ℂ,
      F.eval (fderivEqAdd R (exp (ad D.L ℂ μ))) ≠ 0 ∧ (F.aeval (polynomialMvPolynomial_6 τ.2) ∈ rel τ.1 ∨ ∃ x, (∀ f ∈ rel τ.1, MvPolynomial.eval x f = 0) ∧
        ∀ s, MvPolynomial.eval x (polynomialMvPolynomial_6 τ.2 s) = fderivEqAdd R (exp (ad D.L ℂ μ)) s) from by_contra fun z => z ⟨1, by simp, .inr
    (fpImpl _ _ _ _ (fun _ => rfl) fun F a => by_contra fun b => z ⟨F, b, .inl a⟩)⟩
  obtain ⟨Q, hQ⟩ := evalIdentity_377 R (∏ τ ∈ (ty D.n c).toFinset ×ˢ .univ, F τ)
  have le : k ≤ k ⊔ k₁ ⊔ E := le_sup_left.trans le_sup_left
  have A : ∀ q (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction q), ¬ q ∣ r * p * l → One v (k ⊔ k₁ ⊔ E) → polynomialEqMvPolynomial Q (monotoneAffineHeight j (ρ v.σ)) = 0 := fun q v nd o => by
    obtain ⟨e, N, δ, e0, inlInr_2, d1, d2, d3, mulLePow⟩ := canonicalHeights_5 q v (fun h => nd ((h.mul_right _).mul_right _))
      (o.mono (le_sup_right.trans le_sup_left))
    have fx := (o.mono le).aevalEqU
    obtain ⟨b1Impl, b2Impl, -, -⟩ := a1 _ fx
    obtain ⟨W, w1Impl, w2Impl⟩ := mulLePow p j _ (fun h => nd (h ▸ (dvd_mul_left p r).mul_right l)) ((b1Impl _).2 rfl)
    obtain ⟨V, v1, v2⟩ := mulLePow l symInProof _ (fun h => nd (h ▸ dvd_mul_left l _)) (((a3 _ fx).1 _).2 rfl)
    obtain ⟨-, ⟨W', submoduleExpSym, w⟩, -⟩ := withLpEqStar w1Impl
    obtain ⟨v3, ⟨V', -, gLePow⟩, isDedekindDomainHeightOneSpectrum⟩ := withLpEqStar v1
    have oneLtValuation := oneLtValuation _ p j (ρ v.σ) fun a b => (mulDvdPow p).trans (by
      obtain ⟨u, m, c⟩ := (b1Impl _).2 rfl
      simpa [one_apply] using dvd_add (c 2 a b) (Int.cast_dvd_cast (α := ℤ_[p]) _ _ (hE _ u (o.mono le_sup_right).aevalEqU m a b)))
    have m := inr D _ (mapMatrixFin j b2Impl) oneLtValuation
    generalize monotoneAffineHeight j (ρ v.σ) = γ at *
    obtain ⟨P₀, spanUniv_36, a, u₀, e₀, aevalMemSubmodule⟩ := mulEqDiagonal_5 (A := idealEqFinrank δ) (d2.map (f := algebraMap ℚ ℂ)) (by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans ((congrArg _ (minpoly.aeval ℚ δ)).trans (map_zero _)))
    have a0 : ∀ i, a i ^ e ≠ 0 := fun i => pow_ne_zero _ fun z => spectrum.zero_notMem ℂ d1.1 (e₀ ▸ (spectrumEqRange u₀ a).ge ⟨i, z⟩)
    have e1 : (W' * γ * W) ^ N = idealEqFinrank δ ^ e := (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ γ N).trans
      (show W' * _ * W = _ by rw [mul_assoc, ← w2Impl, ← mul_assoc, mul_eq_one_comm.1 w, one_mul])
    obtain ⟨P, P', g, u, e2, pa⟩ := pNeNatDegree u₀ inlInr_2 a0 (e1.trans (e₀ ▸ diagonalIdentity u₀ a e))
    choose π hπ using pa
    have g0Impl : ∀ i, g i ≠ 0 := fun i z => a0 _ ((hπ i).trans (by rw [z, zero_pow inlInr_2.ne']))
    have aevalMemSubmodule_2 := prodEqOne_4 oneLtValuation g0Impl fun i => (spectrum.units_conjugate' (u := ⟨_, _, w, mul_eq_one_comm.1 w⟩)).le
      ((congrArg (spectrum ℂ) e2).ge ((spectrumEqRange u g).ge ⟨i, rfl⟩))
    have finrankEqSubmodule : ∀ (g : MatrixMvPolynomialCondition D.n ℂ) (ν : MatrixMvPolynomialCondition D.n ℤ) (N : ℕ), (∏ i, g i ^ ν i) ^ N = ∏ i, (g i ^ N) ^ ν i := fun g ν N => by
      rw [← Finset.prod_pow]; simp only [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]
    have arrGt : ∀ ν : MatrixMvPolynomialCondition D.n ℤ, IsOfFinOrder (∏ i, a (π i) ^ ν i) ↔ ∏ i, g i ^ ν i = 1 := fun ν =>
      have e : (∏ i, a (π i) ^ ν i) ^ e = (∏ i, g i ^ ν i) ^ N := by simp only [finrankEqSubmodule, hπ]
      ⟨fun h => aevalMemSubmodule_2 ν (.of_pow (e ▸ h.pow) inlInr_2.ne'), fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, e0, by rw [e, h, one_pow]⟩⟩
    obtain ⟨J, j1Impl, j2Impl⟩ := centerInvariant residueEqZero u (e2 ▸ mul_mem (mul_mem submoduleExpSym m) w1Impl) continuousLinearMapInProof (N := N) fun s s' h => (prodIff_5 g0Impl s s').1 (aevalMemSubmodule_2 _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, inlInr_2, (finrankEqSubmodule _ _ _).trans ((prodIff_5 (fun i => pow_ne_zero N (g0Impl i)) s s').2 (by
        simpa only [← Finset.prod_pow, pow_right_comm _ N] using h))⟩))
    rw [hQ, ← mulIdentity_1089 residueEqZero w1Impl submoduleExpSym w m, e2, ← funext j1Impl, map_prod]
    have mem := (ty D.n c).mem_toFinset.2 ⟨q, minpoly ℚ δ, fun i => a (π i), v.hp.1, (natDegree_le_of_dvd (minpoly_dvd_charpoly δ)
      δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)), d3,
        fun i => mem_rootSet'.2 ((mem_roots'.1 (aevalMemSubmodule _)).imp_right (eval_map_algebraMap _ _).symm.trans), rfl⟩
    refine Finset.prod_eq_zero (Finset.mk_mem_product mem (Finset.mem_univ J)) ?_
    rcases NumberFieldLamCondition ({ν | IsOfFinOrder (∏ i, a (π i) ^ ν i)}, J) with h | ⟨x, x1, x2Impl⟩
    · rw [← evalIdentity_19]
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ h)
      rintro _ ⟨s, s', h, rfl⟩
      simpa [sub_eq_zero] using (prodIff_5 g0Impl s s').1 ((arrGt _).1 h)
    obtain ⟨h, c1, c2⟩ := j2Impl x (fun s s' h => by
      simpa [sub_eq_zero] using x1 _ (Ideal.subset_span ⟨s, s', (arrGt _).2 ((prodIff_5 g0Impl s s').2 h), rfl⟩)) x2Impl
    refine (valuationSubringInProof_2 ⟨_, c1.trans (isDedekindDomainHeightOneSpectrum h (traceIdentity_13 c1 continuousLinearMapInProof).1), fun Q q z z0 => ?_⟩).elim
    rw [← mul_one (residueIdentity _ z), ← gLePow, ← mul_assoc, residueIdentityIdentity (v3 h).symm]
    refine c2 V V' Q (fun i => ?_) z z0
    rw [← e2, e1, ← powIdentity_154 v2.symm, mul_assoc, gLePow, mul_one, ← pow_mul]
    exact (congrArg _ (map_pow (matrixMvPolynomial symInProof) _ _).symm).trans (q _ _ ((SpecialPointFrobenius.rangeIdentity_2 k).pow_mem fx _)
      (((a3 _ ((SpecialPointFrobenius.rangeIdentity_2 k).pow_mem fx _)).1 _).2 ((a3 _ fx).2.2.1 _).symm))
  have B := (tan _ p j {a | ∃ σ, submoduleMatrix_2 (k ⊔ k₁ ⊔ E) σ ∧ intermediateFieldMatrix (S.C D) σ y y a} Q fun a ⟨σ, f, m⟩ => (tan _ p j
    {a | polynomialEqMvPolynomial Q (monotoneAffineHeight j a) = 0} Q fun _ => id).1 a fun i =>
      let ⟨q, v, b1Impl, b2Impl, b3Impl⟩ := a2 _ _ i σ inferInstance le (mul_pos (mul_pos tendstoGtAtTop hMulEqDvd.1.pos) fl.1.pos) f
      ⟨_, A q v b1Impl b2Impl, ((a1 σ fun z h => f z (le h)).1 a).1 m ▸ b3Impl⟩).2 _
    (fun Q' h => h2 _ Q' inferInstance fun σ a f m => h a ⟨σ, f, m⟩) 1
  rw [hQ, one_smul, show fderivEqAdd R _ = fderivEqAdd R (exp (ad D.L ℂ μ)) from funext (Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩), map_prod] at B
  · exact Finset.prod_ne_zero_iff.2 (fun τ _ => hcoordEach τ) B
  · simpa only [fderivEqAdd, Sum.elim_inl, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, matrixIdentity_13] using cls D _ (matrixInProof_14 D.L ℂ) θ μ mulIdentity_3 h1 i
  simpa only [fderivEqAdd, Sum.elim_inr, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, residueEqZero.ex] using cls D _ inrGt θ μ residueEqZero.lie h1 i

end PureShimura.FlipClosedCondition.K
