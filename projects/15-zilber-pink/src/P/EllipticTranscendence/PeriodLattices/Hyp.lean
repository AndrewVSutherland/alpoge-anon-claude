import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.SetTrdeg
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.Z

open JInvariantUnlikelyIntersections (DiscriminantCondition IsCMImpl mvPolynomialAeval_3 AlgebraicNumbersImpl)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev DualNumberInProof (β : Type) : Type := hyp.Germ β

def dualNumber_9 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : DualNumberInProof A →+* DualNumberInProof B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

def dualNumber_6 : ℂ →+* DualNumberInProof ℂ := (Filter.Germ.coeRingHom hyp).comp (Pi.constRingHom ℕ ℂ)

def dualNumber_8 {n : ℕ} (x : ℕ → Fin n → ℂ) : Fin n → DualNumberInProof ℂ :=
  fun i => (Filter.Germ.ofFun (fun m => x m i) : DualNumberInProof ℂ)

def letIDualNumber (K0 : IntermediateField ℚ ℂ) (s : Set (DualNumberInProof ℂ)) : ℕ∞ :=
  letI : Algebra K0 (DualNumberInProof ℂ) := (dualNumber_6.comp (algebraMap K0 ℂ)).toAlgebra
  UnlikelyIntersections.setTrdeg K0 s

def mvPolynomialInProof_339 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Set (MvPolynomial (Fin n) K0) :=
  {F | ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0}

def InjectiveDualNumberCondition : Prop :=
  ∀ (C F : Type) [Field C] [Field F] (f : C →+* F), Function.Injective (dualNumber_9 f)

def IsAlgClosedDualNumberCondition : Prop := ∀ (C : Type) [Field C] [IsAlgClosed C], IsAlgClosed (DualNumberInProof C)

def DerivationAlgebraMapCondition : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∀ f : DualNumberInProof F, Filter.Germ.map D f = 0 → ∃ c : DualNumberInProof C, dualNumber_9 (algebraMap C F) c = f

def DerivationLetICondition : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    letI : Algebra (DualNumberInProof C) (DualNumberInProof F) := (dualNumber_9 (algebraMap C F)).toAlgebra
    ∃ D' : Derivation (DualNumberInProof C) (DualNumberInProof F) (DualNumberInProof F), ∀ f : DualNumberInProof F, D' f = Filter.Germ.map D f

def MvPolynomialMonomialCondition : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (σ : Type) [Fintype σ]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F),
    ((∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : DualNumberInProof C)) ≠ 0 ↔
        ∀ᶠ m in hyp, (∑ s ∈ S, MvPolynomial.monomial s (c s m)) ≠ 0) ∧
      (MvPolynomial.eval₂ (dualNumber_9 (algebraMap C F))
          (fun i => (Filter.Germ.ofFun (fun m => y m i) : DualNumberInProof F))
          (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : DualNumberInProof C)) = 0 ↔
        ∀ᶠ m in hyp,
          MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m)) = 0)

def OfFunCondition_4 : Prop := ∀ (β : Type) [Finite β] (f : ℕ → β), ∃ b : β, ∀ᶠ m in hyp, f m = b

abbrev IooCarrier : Type := Set.Ioo (0 : ℝ) 1

def iooCarrier_2 : Set (IooCarrier → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : IooCarrier, f t = F t}

def subringInProof_2 : Subalgebra ℂ (IooCarrier → ℂ) where
  carrier := iooCarrier_2
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def ioo (f : IooCarrier → ℂ) : ℝ → ℂ := fun t => if h : t ∈ Set.Ioo (0 : ℝ) 1 then f ⟨t, h⟩ else 0

def vandermondeGtDet (f : IooCarrier → ℂ) : IooCarrier → ℂ := fun t => deriv (ioo f) t

def IsDomainSubringCondition_2 : Prop := IsDomain subringInProof_2

def SubringIooCarrierCondition : Prop := ∀ f ∈ subringInProof_2, f ≠ 0 → {t : IooCarrier | f t = 0}.Countable

def IsDomainSubringCondition : Prop :=
  ∀ [IsDomain subringInProof_2], ∃ D : Derivation ℂ (FractionRing subringInProof_2) (FractionRing subringInProof_2),
    (∀ f : subringInProof_2, ∃ g : subringInProof_2, (g : IooCarrier → ℂ) = vandermondeGtDet f ∧
      D (algebraMap subringInProof_2 (FractionRing subringInProof_2) f) = algebraMap subringInProof_2 (FractionRing subringInProof_2) g) ∧
    ∀ u : FractionRing subringInProof_2, D u = 0 → ∃ c : ℂ, algebraMap ℂ (FractionRing subringInProof_2) c = u

def SubringIooCarrierCondition_2 : Prop := ∀ f : subringInProof_2, (∃ s t : IooCarrier, (f : IooCarrier → ℂ) s ≠ (f : IooCarrier → ℂ) t) → Transcendental ℂ f

def MvPolynomialTotalDegreeCondition_10 : Prop :=
  ∀ τ : UpperHalfPlane,
    Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
        (EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ) / 12 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ) / 3 ∧
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
        (EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2) / 2

def MatrixMvPolynomialCondition_3 : Prop :=
  ∀ z : IooCarrier → ℂ, z ∈ subringInProof_2 → ∀ hz : ∀ s, 0 < (z s).im,
    (fun s => 2 * Real.pi * Complex.I * z s / 12) ∈ subringInProof_2 ∧
      (fun s => EisensteinSeries.E2 ⟨z s, hz s⟩) ∈ subringInProof_2 ∧
      (fun s => ModularForm.E₄ ⟨z s, hz s⟩) ∈ subringInProof_2 ∧
      (fun s => ModularForm.E₆ ⟨z s, hz s⟩) ∈ subringInProof_2 ∧
      (∀ s : IooCarrier,
        let t : IooCarrier → ℂ := fun s => 2 * Real.pi * Complex.I * z s / 12
        let P : IooCarrier → ℂ := fun s => EisensteinSeries.E2 ⟨z s, hz s⟩
        let Q : IooCarrier → ℂ := fun s => ModularForm.E₄ ⟨z s, hz s⟩
        let R : IooCarrier → ℂ := fun s => ModularForm.E₆ ⟨z s, hz s⟩
        vandermondeGtDet P s = vandermondeGtDet t s * (P s ^ 2 - Q s) ∧ vandermondeGtDet Q s = vandermondeGtDet t s * (4 * (P s * Q s - R s)) ∧
          vandermondeGtDet R s = vandermondeGtDet t s * (6 * (P s * R s - Q s ^ 2)) ∧ Q s ^ 3 ≠ R s ^ 2 ∧
            UnlikelyIntersections.jInvariant Q R s = UnlikelyIntersections.upperHalfPlaneOfComplex (z s)) ∧
      ((∃ s s' : IooCarrier, z s ≠ z s') → ∃ s s' : IooCarrier, UnlikelyIntersections.upperHalfPlaneOfComplex (z s) ≠ UnlikelyIntersections.upperHalfPlaneOfComplex (z s'))

def LieCastCondition : Prop :=
  ∀ z w : IooCarrier → ℂ, z ∈ subringInProof_2 → w ∈ subringInProof_2 → (∀ s, 0 < (z s).im) → (∀ s, 0 < (w s).im) →
    (∃ s s' : IooCarrier, z s ≠ z s') → (∃ s s' : IooCarrier, w s ≠ w s') →
    ∀ H G : MvPolynomial (Fin 2) ℂ, H ≠ 0 → G ≠ 0 →
      (∀ s, MvPolynomial.eval ![z s, w s] H = 0) →
      (∀ s, MvPolynomial.eval ![UnlikelyIntersections.upperHalfPlaneOfComplex (z s), UnlikelyIntersections.upperHalfPlaneOfComplex (w s)] G = 0) →
        ∃ N : ℕ, N ≤ G.degreeOf 1 ∧ ∀ s, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (z s)) (UnlikelyIntersections.upperHalfPlaneOfComplex (w s))

def T2Impl : Prop :=
  ∀ (mvPolynomialInProof : Type) [Field mvPolynomialInProof] [Algebra mvPolynomialInProof ℂ] (n : ℕ) (x0 : Fin n → ℂ) (I : Finset (Fin n)),
    I.Nonempty → AlgebraicIndependent mvPolynomialInProof (fun i : I => x0 i) →
      (∀ i, IsAlgebraic (IntermediateField.adjoin mvPolynomialInProof (x0 '' (I : Set (Fin n)))) (x0 i)) →
        ∃ z : Fin n → IooCarrier → ℂ, (∀ i, z i ∈ subringInProof_2) ∧ (∀ i s, 0 < (z i s).im) ∧
          (∀ F : MvPolynomial (Fin n) mvPolynomialInProof,
            (∀ s, MvPolynomial.aeval (fun i => UnlikelyIntersections.upperHalfPlaneOfComplex (z i s)) F = 0) ↔ MvPolynomial.aeval x0 F = 0) ∧
          (∀ i ∈ I, ∃ s s' : IooCarrier, z i s ≠ z i s') ∧
          ∀ i ∈ I, ∀ i' ∈ I, ∃ c : ℂ, ∀ s, z i s - z i' s = c

def IntermediateFieldCountableCondition_2 : Prop :=
  ∀ K : IntermediateField ℚ ℂ, Countable K → ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent K t

def IntermediateFieldAlgebraicCondition_3 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : Type) [Field L] [Algebra K L] (r : ℕ) (b : Fin r → L),
    AlgebraicIndependent K b → Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range b)) L →
      ∀ t : Fin r → ℂ, AlgebraicIndependent K t → ∃ ι : L →ₐ[K] ℂ, ∀ i, ι (b i) = t i

def IntermediateFieldCountableCondition_3 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (L : IntermediateField K ℂ), Countable L →
    ∀ ι : L →ₐ[K] ℂ, ∃ σ σ' : ℂ →+* ℂ, (∀ y : L, σ (y : ℂ) = ι y) ∧ ∀ y : L, σ' (ι y) = (y : ℂ)

def IsCMCondition_7 : Prop :=
  ∀ σ : ℂ →+* ℂ, (∀ (N : ℕ) (x y : ℂ), DiscriminantCondition N (σ x) (σ y) ↔ DiscriminantCondition N x y) ∧
    ∀ x : ℂ, IsCMImpl (σ x) ↔ IsCMImpl x

def OfFunCondition_3 {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := UnlikelyIntersections.CardIsCMCondition {x} r

def RangeCondition_4 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) : Prop :=
  (∀ᶠ m in hyp, OfFunCondition_3 (x m) r ∧ (w : ℕ∞) ≤ UnlikelyIntersections.setTrdeg K0 (Set.range (x m))) ∧
    ∀ (N : ℕ) (i k : Fin n), (i ≠ k ∨ 2 ≤ N) → ∀ᶠ m in hyp, ¬ DiscriminantCondition N (x m i) (x m k)

def IntermediateFieldRangeCondition_2 : Prop :=
  ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) (r w : ℕ) (σ : ℕ → ℂ →ₐ[K0] ℂ),
    (RangeCondition_4 K0 x r w → RangeCondition_4 K0 (fun m i => σ m (x m i)) r w) ∧
      mvPolynomialInProof_339 K0 (fun m i => σ m (x m i)) = mvPolynomialInProof_339 K0 x

def ArithmeticActionSpanBoundCondition : Prop :=
  ∃ C : ℝ, ∀ (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ), (∀ r s : Fin 2, ∃ m : ℤ, g r s = m) →
    0 < g.det → |z.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ z.im → |w.re| ≤ 1 / 2 → Real.sqrt 3 / 2 ≤ w.im →
      ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)) →
        ∀ r s : Fin 2, |g r s| ≤ C * g.det ^ 2

def IdealMvPolynomialCondition_55 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ K0 : IntermediateField ℚ ℂ,
    Countable K0 → ∃ x ∈ mvPolynomialAeval_3 q, (UnlikelyIntersections.trdegMvPolynomial q : ℕ∞) ≤ UnlikelyIntersections.setTrdeg K0 (Set.range x) ∧
      ∀ F : MvPolynomial (Fin n) AlgebraicNumbersImpl, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ) F ∈ q

def IdealMvPolynomialCondition_6 : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)), q.IsPrime → ∀ x ∈ mvPolynomialAeval_3 q,
    (∀ F : MvPolynomial (Fin n) AlgebraicNumbersImpl, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ) F ∈ q) →
      (∀ (N : ℕ) (i k : Fin n), DiscriminantCondition N (x i) (x k) → ∀ y ∈ mvPolynomialAeval_3 q, DiscriminantCondition N (y i) (y k)) ∧
        ∀ r : ℕ, UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 q) r ↔ OfFunCondition_3 x r

def PrimesSubCondition : Prop :=
  ∀ (N : ℕ) (x y : ℂ), DiscriminantCondition N x y → IsAlgebraic (IntermediateField.adjoin AlgebraicNumbersImpl {x}) y

def PowerSeriesCoeffCondition {n : ℕ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (subgroupEquiv_3 : Finset (Fin n))
    (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) : Prop :=
  (∀ (i : Fin n) (r s : Fin 2), ContinuousOn (fun t => g t i r s) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => g t i r s) (Set.Ioo 0 1)) ∧
  (∀ i : Fin n, ContinuousOn (fun t => z t i) (Set.Icc 0 1) ∧
    AnalyticOnNhd ℝ (fun t => z t i) (Set.Ioo 0 1)) ∧
  (∃ t ∈ Set.Icc (0 : ℝ) 1, z t ≠ z 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, UnlikelyIntersections.ballInProof (z t) ∈ UnlikelyIntersections.mvPolynomialEval_6 subgroupInProof_8 ∧ ∀ i : Fin n,
    0 < (z t i).im ∧ (g t i).det ≠ 0 ∧
      g t i 0 0 * z t (a i) + g t i 0 1 = z t i * (g t i 1 0 * z t (a i) + g t i 1 1) ∧
      (i ∈ subgroupEquiv_3 → g t i 1 0 ≠ 0)) ∧
  ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval ![g t i r s, g t i' r' s'] H = 0

def SubgroupMvPolynomialCondition_13 : Prop :=
  ∀ (n : ℕ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (subgroupEquiv_3 : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ subgroupEquiv_3 → i ∈ subgroupEquiv_3) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (subringMvPolynomial : Finset (Fin n → ℂ)),
      (∀ z ∈ subringMvPolynomial, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ UnlikelyIntersections.SubgroupDetCondition subgroupInProof_8 a subgroupEquiv_3 g z) →
      c * T ^ ε < (subringMvPolynomial.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          PowerSeriesCoeffCondition subgroupInProof_8 a subgroupEquiv_3 g z ∧ z 0 ∈ subringMvPolynomial

def OfFunCondition_7 : Prop := UnlikelyIntersections.SubgroupMvPolynomialCondition_8 → SubgroupMvPolynomialCondition_13

def DepConstantFamilyCondition (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r w : ℕ), RangeCondition_4 K0 x r w →
    (n : ℕ∞) + w ≤ r + letIDualNumber K0 (Set.range (dualNumber_8 x))

def IntermediateFieldRangeCondition_3 (n : ℕ) : Prop :=
  ∀ K0 : IntermediateField ℚ ℂ, K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), RangeCondition_4 K0 x r 0 →
    (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) → (n : ℕ∞) ≤ r + letIDualNumber K0 (Set.range (dualNumber_8 x))

def SubringPullCondition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B → SubgroupMvPolynomialCondition_13 → ∀ n : ℕ, DepConstantFamilyCondition n

def DepTauCardDepData {n : ℕ} (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ subgroupEquiv_3 ↔ IsCMImpl (y i)) ∧ (∀ i ∈ subgroupEquiv_3, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ subgroupEquiv_3 → a i ∈ T ∧ a i ∉ subgroupEquiv_3 ∧ ∃ N : ℕ, DiscriminantCondition N (y (a i)) (y i)

open Classical in
def mvPolynomialInProof_169 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  subgroupInProof_8.image (MvPolynomial.map (algebraMap K0 ℂ))

def submoduleMatrix_9 : Prop := ∀ n : ℕ, IntermediateFieldRangeCondition_3 n → DepConstantFamilyCondition n

def ModelClosedConditionCondition_2 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B → SubgroupMvPolynomialCondition_13 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      RangeCondition_4 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n)
          (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ RangeCondition_4 K0 x' r 0 ∧
          letIDualNumber K0 (Set.range (dualNumber_8 x')) = letIDualNumber K0 (Set.range (dualNumber_8 x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ mvPolynomialInProof_339 K0 x' ↔ F ∈ Ideal.span (subgroupInProof_8 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, DepTauCardDepData T subgroupEquiv_3 a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ UnlikelyIntersections.ballInProof (z 0) = x' m

def IntermediateFieldFiniteDimensional_10 (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCMImpl x → DiscriminantCondition N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → IsCMImpl x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ DiscriminantCondition N x x

def IntermediateFieldIsAlgebraic_2 : Prop :=
  ∀ c κ : ℝ, IntermediateFieldFiniteDimensional_10 c κ → SubgroupMvPolynomialCondition_13 →
    ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), r < n →
      RangeCondition_4 K0 x r 0 → (∀ᶠ m in hyp, ∀ i, IsAlgebraic K0 (x m i)) →
        ∃ (x' : ℕ → Fin n → ℂ) (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n)
          (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0)),
          (∀ m, ∃ σ : ℂ →ₐ[K0] ℂ, x' m = fun i => σ (x m i)) ∧ RangeCondition_4 K0 x' r 0 ∧
          letIDualNumber K0 (Set.range (dualNumber_8 x')) = letIDualNumber K0 (Set.range (dualNumber_8 x)) ∧ T.card ≤ r ∧
          (∀ F, F ∈ mvPolynomialInProof_339 K0 x' ↔ F ∈ Ideal.span (subgroupInProof_8 : Set (MvPolynomial (Fin n) K0))) ∧
          ∀ᶠ m in hyp, DepTauCardDepData T subgroupEquiv_3 a (x' m) ∧
            ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
              PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ UnlikelyIntersections.ballInProof (z 0) = x' m

def OfFunCondition_6 : Prop := JInvariantUnlikelyIntersections.IntermediateFieldFiniteDimensional_2 → IntermediateFieldIsAlgebraic_2 → ModelClosedConditionCondition_2

theorem ofFunInProof_3 : OfFunCondition_6 := by
  intro coeEvalRingHom hContDiffAtIdentity_8 A B hA hU hPW
  obtain ⟨κ, hκ, hIdealIdentity_9⟩ := coeEvalRingHom B
  obtain ⟨c, hc, hReduceOrderEqRange⟩ := hIdealIdentity_9 A hA hU
  exact hContDiffAtIdentity_8 c κ ⟨hκ, hc, hReduceOrderEqRange⟩ hPW

def intermediateFieldInProof_57 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (inlInProof : Fin n → ℂ) (J : Finset (Fin n)) :
    IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (((algebraicClosure ℚ ℂ : IntermediateField ℚ ℂ) : Set ℂ) ∪
    (K0 : Set ℂ) ∪ inlInProof '' (J : Set (Fin n)))

open Classical in
def IccUnivCondition {n : ℕ} (K0 : IntermediateField ℚ ℂ) (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n)
    (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ)) (z : ℝ → Fin n → ℂ) (inlInProof : Fin n → ℂ) : Prop :=
  ∃ (J T1 I : Finset (Fin n)) (x0 : Fin n → ℂ),
    (∀ i, i ∈ J ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, z t i = z 0 i) ∧ J ≠ Finset.univ ∧ Disjoint T1 J ∧
    (∀ i, i ∉ J → ∃ k ∈ T1, ∃ N : ℕ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (z t i)) (UnlikelyIntersections.upperHalfPlaneOfComplex (z t k))) ∧ DiscriminantCondition N (x0 i) (x0 k)) ∧
    (∀ i ∈ T1, ∀ k ∈ T1, i ≠ k → ∀ N : ℕ,
      ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1, DiscriminantCondition N (UnlikelyIntersections.upperHalfPlaneOfComplex (z t i)) (UnlikelyIntersections.upperHalfPlaneOfComplex (z t k))) ∧
    I ⊆ T1 ∧ I.Nonempty ∧ T1.card + ((J \ subgroupEquiv_3).image a).card ≤ I.card + T.card ∧
    x0 ∈ UnlikelyIntersections.mvPolynomialEval_6 subgroupInProof_8 ∧ (∀ i ∈ J, x0 i = inlInProof i) ∧
    AlgebraicIndependent (intermediateFieldInProof_57 K0 inlInProof J) (fun i : I => x0 i) ∧
    (∀ i, IsAlgebraic (IntermediateField.adjoin (intermediateFieldInProof_57 K0 inlInProof J) (x0 '' (I : Set (Fin n)))) (x0 i)) ∧
    ∀ F : MvPolynomial (Fin n) (intermediateFieldInProof_57 K0 inlInProof J), MvPolynomial.aeval x0 F = 0 → MvPolynomial.aeval inlInProof F = 0

def subgroupInProof_7 : Prop :=
  UnlikelyIntersections.RamanujanTrdegSum → ∀ (n : ℕ) (K0 : IntermediateField ℚ ℂ), K0.FG →
    ∀ (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) ℂ))
      (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ) (inlInProof : Fin n → ℂ),
      DepTauCardDepData T subgroupEquiv_3 a inlInProof → PowerSeriesCoeffCondition subgroupInProof_8 a subgroupEquiv_3 g z → UnlikelyIntersections.ballInProof (z 0) = inlInProof → IccUnivCondition K0 T subgroupEquiv_3 a subgroupInProof_8 z inlInProof

def IntermediateFieldSubgroupEquiv : Prop :=
  UnlikelyIntersections.RamanujanTrdegSum → ∀ n : ℕ, (∀ n' < n, DepConstantFamilyCondition n') →
    ∀ (K0 : IntermediateField ℚ ℂ), K0.FG → ∀ (x : ℕ → Fin n → ℂ) (r : ℕ), RangeCondition_4 K0 x r 0 →
      ∀ (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0)),
        T.card ≤ r → (∀ F, F ∈ mvPolynomialInProof_339 K0 x ↔ F ∈ Ideal.span (subgroupInProof_8 : Set (MvPolynomial (Fin n) K0))) →
        (∀ᶠ m in hyp, DepTauCardDepData T subgroupEquiv_3 a (x m) ∧
          ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
            PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ UnlikelyIntersections.ballInProof (z 0) = x m ∧ IccUnivCondition K0 T subgroupEquiv_3 a (mvPolynomialInProof_169 subgroupInProof_8) z (x m)) →
          (n : ℕ∞) ≤ r + letIDualNumber K0 (Set.range (dualNumber_8 x))

def SubmoduleMatrixSubgroupCondition_4 : Prop := UnlikelyIntersections.RamanujanTrdegSum → submoduleMatrix_9 → ModelClosedConditionCondition_2 → subgroupInProof_7 → IntermediateFieldSubgroupEquiv → SubringPullCondition

def IsCMCondition_6 {n : ℕ} (Y : Set (Fin n → ℂ)) (T : Finset (Fin n)) : Prop :=
  ∀ i : Fin n, (∃ c : ℂ, IsCMImpl c ∧ ∀ x ∈ Y, x i = c) ∨ ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, DiscriminantCondition N (x a) (x i)

def IsCMConditionCardCondition {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) (T' : Finset (Fin n)) : Prop :=
  IsCMCondition_6 (mvPolynomialAeval_3 p) T' ∧ T'.card = sInf {r : ℕ | UnlikelyIntersections.CardIsCMCondition (mvPolynomialAeval_3 p) r}

def IdealMvPolynomialCondition_78 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ T' : Finset (Fin n), IsCMConditionCardCondition p T' →
    (∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ mvPolynomialAeval_3 p, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N y i k) ∧
      ∃ X : ℕ, ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → UnlikelyIntersections.polynomialMvPolynomial_2 q < UnlikelyIntersections.polynomialMvPolynomial_2 p →
        ∃ i ∈ T', ∃ k ∈ T', ∃ N : ℕ, N ≤ X ∧ ∀ y ∈ mvPolynomialAeval_3 q, JInvariantUnlikelyIntersections.ValuationSubmonoidCondition N y i k

def IdealMvPolynomialCondition_5 : Prop := (∀ n : ℕ, DepConstantFamilyCondition n) → IdealMvPolynomialCondition_78

def IdealMvPolynomialCondition_118 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ UnlikelyIntersections.polynomialMvPolynomial_2 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → UnlikelyIntersections.polynomialMvPolynomial_2 q < e →
          ∃ q' ∈ Qs, q' ≤ q

def IdealMvPolynomialCondition_87 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
        UnlikelyIntersections.polynomialMvPolynomial_2 q < UnlikelyIntersections.polynomialMvPolynomial_2 q'}.Finite

def OfFunCondition : Prop := IdealMvPolynomialCondition_78 → IdealMvPolynomialCondition_118

def OfFunCondition_2 : Prop := IdealMvPolynomialCondition_118 → IdealMvPolynomialCondition_87

def OfFunCondition_5 : Prop := UnlikelyIntersections.IdealMvPolynomialCondition_25 → UnlikelyIntersections.IdealMvPolynomialCondition_12

def SubmoduleMatrixSubgroupCondition_2 : Prop :=
  UnlikelyIntersections.SubgroupMvPolynomialCondition_8 → UnlikelyIntersections.RamanujanTrdegSum → OfFunCondition_7 → submoduleMatrix_9 → ModelClosedConditionCondition_2 → subgroupInProof_7 → IntermediateFieldSubgroupEquiv → IdealMvPolynomialCondition_5 → OfFunCondition → UnlikelyIntersections.IdealMvPolynomialCondition_25

def SubmoduleMatrixSubgroupCondition : Prop :=
  UnlikelyIntersections.SubgroupMvPolynomialCondition_8 → UnlikelyIntersections.RamanujanTrdegSum → OfFunCondition_7 → submoduleMatrix_9 → ModelClosedConditionCondition_2 → subgroupInProof_7 → IntermediateFieldSubgroupEquiv → IdealMvPolynomialCondition_5 → OfFunCondition → OfFunCondition_2 → UnlikelyIntersections.IdealMvPolynomialCondition_18

def SubmoduleMatrixSubgroupCondition_5 : Prop :=
  UnlikelyIntersections.SubgroupMvPolynomialCondition_8 → UnlikelyIntersections.RamanujanTrdegSum → OfFunCondition_7 → submoduleMatrix_9 → ModelClosedConditionCondition_2 → subgroupInProof_7 → IntermediateFieldSubgroupEquiv → IdealMvPolynomialCondition_5 → OfFunCondition → OfFunCondition_5 → UnlikelyIntersections.IdealMvPolynomialCondition_12

theorem iffIff_22 : UnlikelyIntersections.IdealMvPolynomialCondition_25 ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B → IdealMvPolynomialCondition_118 := Iff.rfl

theorem iffIff_14 : UnlikelyIntersections.IdealMvPolynomialCondition_18 ↔ ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimates.NumberFieldAffineHeightCondition A B → IdealMvPolynomialCondition_87 := Iff.rfl

theorem dualNumberInjective : InjectiveDualNumberCondition := fun _ _ _ _ f => (dualNumber_9 f).injective

theorem univInProof_35 {n : ℕ} (y : Fin n → ℂ) (hy : ∀ i, IsCMImpl (y i)) :
    DepTauCardDepData ∅ Finset.univ id y :=
  ⟨fun i => ⟨fun _ => hy i, fun _ => Finset.mem_univ i⟩, fun _ _ => rfl,
    fun i hi => absurd hi (Finset.notMem_empty i), fun i hi => absurd (Finset.mem_univ i) hi⟩

end

end UnlikelyIntersections.Z
