import P.PointedCurveHeights.CurvesDiscsAndForms.Smooth
import P.MilnorWoodMethod.RootMonodromy.TopologicalSpaceIsPreconnected
import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

section
variable {k d : ℕ}

def existsMvPolynomialAeval_2 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : CardZModCondition k → R) (φ f : S) : S :=
  f ^ k - φ ^ (k + 1) + ∑ p : CardZModCondition k, c p • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ))

def OrderEncardCondition (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) : Prop :=
  (∀ y ∈ A, y.order ≤ 0) ∧ {j : ℕ | ∀ y ∈ A, y.order ≠ -j}.encard = γ

def IsCompositumAlgebraMapCondition (A B : Subalgebra ℂ ℂ⸨X⸩) : Prop := ∀ y, y ∈ B ↔ IsIntegral A y ∧ ∃ a ∈ A, a ≠ 0 ∧ a * y ∈ A

variable {A : Subalgebra ℂ ℂ⸨X⸩}

def BijectiveOfRealCondition (φ : A) (b : Fin k → A) : Prop := ∀ y, ∃! q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a

def pts (φ : A) (T : ℂ) : Set (A →ₐ[ℂ] ℂ) := {x | x φ = T}

def cardEqT (φ : A) (h : Fin k → A) (T : ℂ) : ℂ := (Matrix.of fun a a' => ∑ᶠ x ∈ pts φ T, x (h a) * x (h a')).det

def IsAlgClosedCondition (k : ℕ) (φ : A) (D : ℂ[X]) : Prop := ∃ (b : Fin k → A) (c : ℂ), BijectiveOfRealCondition φ b ∧ c ≠ 0 ∧
  ∀ᶠ T in cofinite, cardEqT φ b T = c * D.eval T

def CoeffConditionCondition (φ f : A) (u : ComputableIrreducibleCondition k d) : Prop :=
  CoeffCondition_2 k φ.1 ∧ CoeffCondition_2 (k + 1) f.1 ∧ existsMvPolynomialAeval_2 u.1 φ f = 0 ∧ IsAlgClosedCondition k φ (orderEqLeadingCoeff u.2)

def shift {R : Type} [CommRing R] {g : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (k : ℕ) (a : Fin k → R) : R⸨X⸩ := C.f k + ∑ j, a j • C.f j

end

def CardInjectiveSupportMonomialPrimes : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] (C : MvPolynomialPolynomialConstBallData R g), C.IsAdmissibleImpl →
  (∀ y, y ∈ C.ring ↔ y ∈ Submodule.span R (range C.f)) ∧
  (∀ y ∈ C.ring, ∀ m : ℕ, (∀ n < -(m : ℤ), y.coeff n = 0) → y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) ∧
  (∀ (j : ℕ) (n : ℤ), n < -(j : ℤ) → n ≤ -(2 * g : ℕ) → (C.f j).coeff n = 0) ∧
  (∀ k ≥ 2 * g, ∀ y, (y ∈ C.ring ∧ CoeffCondition_2 k y) ↔ ∃ a, y = shift C k a) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).IsAdmissibleImpl ∧ ∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring

def IsAdmissibleSubalgebraCondition : Prop := (∀ (g : ℕ) (C : MvPolynomialPolynomialConstBallData ℂ g), C.IsAdmissibleImpl → OrderEncardCondition C.ring g) ∧ ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ),
  OrderEncardCondition A γ → (∀ j ≥ 2 * γ, ∃ y ∈ A, CoeffCondition_2 j y) ∧
  (γ = 0 → ∃ T, CoeffCondition_2 1 T ∧ A = Algebra.adjoin ℂ {T}) ∧
  (∀ A' ≤ A, ∀ δ : ℕ, Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ →
    OrderEncardCondition A' (γ + δ) ∧ ∀ y ∈ A, ∃ y' ∈ A', ∀ n : ℤ, n ≤ -(2 * (γ + δ) : ℕ) → (y - y').coeff n = 0) ∧
  ∃ B γ', IsCompositumAlgebraMapCondition A B ∧ A ≤ B ∧ OrderEncardCondition B γ' ∧ IsIntegrallyClosed B ∧ (IsIntegrallyClosed A ↔ B = A)

def SubalgebraCoeffConditionCondition : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), OrderEncardCondition A γ → 0 < k → CoeffCondition_2 k φ.1 →
  CoeffCondition_2 (k + 1) f.1 → (∃ b : Fin k → A, BijectiveOfRealCondition φ b) ∧ (∃! c : CardZModCondition k → ℂ, existsMvPolynomialAeval_2 c φ f = 0) ∧
  (∀ T, (pts φ T).Finite) ∧ ∀ (d : ℕ) (u : ComputableIrreducibleCondition k d), existsMvPolynomialAeval_2 u.1 φ f = 0 → (∀ᶠ T in cofinite, (u.F T).Separable) ∧
    ∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k ∧ ((u.F T).Separable → BijOn (fun x => x f) (pts φ T) ((u.F T).rootSet ℂ))

def SubalgebraCoeffConditionCondition_2 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A), OrderEncardCondition A γ → 0 < k → CoeffCondition_2 k φ.1 →
  CoeffCondition_2 (k + 1) f.1 → (∃! D : ℂ[X], D.Monic ∧ IsAlgClosedCondition k φ D) ∧
  (∀ (b h : Fin k → A) (M : Matrix (Fin k) (Fin k) ℂ[X]) (T : ℂ), (∀ a, h a = ∑ a', aeval φ (M a a') * b a') →
    cardEqT φ h T = M.det.eval T ^ 2 * cardEqT φ b T) ∧
  (∀ D (b : Fin k → A), IsAlgClosedCondition k φ D → BijectiveOfRealCondition φ b → ∃ c ≠ (0 : ℂ), ∀ T, (pts φ T).ncard = k → cardEqT φ b T = c * D.eval T) ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ' : ℕ) (i : A ≤ B) (D D' : ℂ[X]), OrderEncardCondition B γ' → D.Monic → D'.Monic → IsAlgClosedCondition k φ D →
    IsAlgClosedCondition k (Subalgebra.inclusion i φ) D' → ∃ η : ℂ[X], η.Monic ∧ D = D' * η ^ 2 ∧ γ' + η.natDegree = γ ∧
      ∀ y ∈ B, aeval φ.1 η * y ∈ A

def ModelSubmoduleCondition : Prop := ∀ (g k : ℕ) (R : Type) [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) (φ : R⸨X⸩), C.IsAdmissibleImpl → 0 < k → φ ∈ C.ring →
  CoeffCondition_2 k φ → ∃ χ : R[X], χ.Monic ∧ (∀ y ∈ C.ring, ∃ q : Fin k → R[X],
    aeval φ χ * y = ∑ a, aeval φ (q a) * C.f (2 * g + a)) ∧ ∀ (ρ : R →+* ℂ) (φ' : (C.map ρ).ring)
      (b : Fin k → (C.map ρ).ring) (M : Matrix (Fin k) (Fin k) ℂ[X]), φ'.1 = φ.map ρ → BijectiveOfRealCondition φ' b →
      (∀ a : Fin k, (C.map ρ).f (2 * g + a) = ∑ a', aeval φ'.1 (M a a') * (b a').1) →
        (χ.map ρ).natDegree = g ∧ ∃ c ≠ (0 : ℂ), M.det = Polynomial.C c * χ.map ρ

def BelowFinsuppCondition : Prop := ∀ k m : ℕ, 0 < k → ∃ c ≠ (0 : ℤ), ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ f : A) (h : Fin k → A),
  OrderEncardCondition A γ → CoeffCondition_2 k φ.1 → CoeffCondition_2 (k + 1) f.1 → (∀ a : Fin k, CoeffCondition_2 (m + a) (h a).1) → ∃ D : ℂ[X], D.Monic ∧
    D.natDegree + 1 = 2 * m + k ∧ ∀ T, (pts φ T).ncard = k → cardEqT φ h T = c * D.eval T

def IsAdmissibleCoeffConditionCondition_2 : Prop := ∀ g k d : ℕ, 0 < k → d + 1 = 2 * g + k → ∃ c ≠ (0 : ℤ), ∀ (R : Type) [CommRing R] (C : MvPolynomialPolynomialConstBallData R g)
  (φ f : R⸨X⸩), C.IsAdmissibleImpl → φ ∈ C.ring → f ∈ C.ring → CoeffCondition_2 k φ → CoeffCondition_2 (k + 1) f → ∃ (e : CardZModCondition k → R) (D : R[X]),
    ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring), φ'.1 = φ.map ρ → f'.1 = f.map ρ → ∃ u : ComputableIrreducibleCondition k d, CoeffConditionCondition φ' f' u ∧
      u.1 = ρ ∘ e ∧ D.map ρ = Polynomial.C (c : ℂ) * orderEqLeadingCoeff u.2

def IsAdmissibleCoeffConditionCondition : Prop := ∀ g k d : ℕ, 0 < k → ∃ c ≠ (0 : ℂ), ∀ (R : Type) [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) (φ f : R⸨X⸩)
  (h : Fin k → R⸨X⸩), C.IsAdmissibleImpl → φ ∈ C.ring → f ∈ C.ring → CoeffCondition_2 k φ → CoeffCondition_2 (k + 1) f → (∀ a, h a ∈ C.ring) →
  ∃ (I E : R[X]) (P : Fin k → Fin k → R[X]), ∀ (ρ : R →+* ℂ) (φ' f' : (C.map ρ).ring) (h' : Fin k → (C.map ρ).ring)
    (u : ComputableIrreducibleCondition k d), φ'.1 = φ.map ρ → f'.1 = f.map ρ → (∀ a, (h' a).1 = (h a).map ρ) → CoeffConditionCondition φ' f' u → ∀ T,
      (u.F T).Separable → cardEqT φ' h' T = (orderEqLeadingCoeff u.2).eval T * (c * I.eval₂ ρ T) ^ 2 ∧ E.eval₂ ρ T ≠ 0 ∧
        ∀ x ∈ pts φ' T, ∀ a, E.eval₂ ρ T * x (h' a) = ∑ i, (P a i).eval₂ ρ T * x f' ^ (i : ℕ)

def MvPolynomialDenCondition : Prop := ∀ (g : ℕ) (P : Type) [Nonempty P] (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → MvPolynomialPolynomialConstBallData ℂ g),
  (∀ p, (C p).IsAdmissibleImpl ∧ (C p).cardLeDistBound = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → ∃ C₀ : MvPolynomialPolynomialConstBallData S g, C₀.IsAdmissibleImpl ∧
    ∀ p, C₀.map ((Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom) = C p

def SubalgebraIsAdmissibleCondition : Prop := ∀ (g k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (C : P → MvPolynomialPolynomialConstBallData ℂ g)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (C p).IsAdmissibleImpl ∧ (C p).cardLeDistBound = G) → (∀ j w, (fun p => (C p).c j w) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ u : P → ComputableIrreducibleCondition k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
    (fun p => (orderEqLeadingCoeff (u p).2).discr) ∈ S ∧ ∀ p (φ f : (C p).ring), φ.1 = shift (C p) k (a p) →
      f.1 = shift (C p) (k + 1) (a' p) → ∀ v, CoeffConditionCondition φ f v ↔ v = u p

def ModelRedGradeData : Prop := ∀ (k d : ℕ) (κ : ℂ) (u : ComputableIrreducibleCondition k d), κ ≠ 0 → 0 < k →
  ((orderEqLeadingCoeff (u.evalIff κ).2).Separable ↔ (orderEqLeadingCoeff u.2).Separable) ∧ ((u.evalIff κ).SubMatrixLowRelEqCases ↔ u.SubMatrixLowRelEqCases) ∧
  ∀ (A A' : Subalgebra ℂ ℂ⸨X⸩) (Φ : A ≃ₐ[ℂ] A') (φ f : A) (φ' f' : A'), CoeffCondition_2 k φ.1 → CoeffCondition_2 (k + 1) f.1 →
    Φ φ = κ ^ k • φ' → Φ f = κ ^ (k + 1) • f' → CoeffConditionCondition φ' f' u → CoeffConditionCondition φ f (u.evalIff κ)

def zModGtAdd {k d : ℕ} (u : ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 1) ℂ) : SpaceMvPolynomialIsCoveringMapOnData (ℂ × ℂ) 1 := ⟨u.aevalEqAlgebraMap univ, fun z _ => z.1, Δ⟩

def IsAlgClosedAlgebraMapCondition : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : ComputableIrreducibleCondition k d), OrderEncardCondition B γ → 0 < k →
  CoeffCondition_2 k φ.1 → CoeffCondition_2 (k + 1) f.1 → existsMvPolynomialAeval_2 u.1 φ f = 0 → IsIntegrallyClosed B →
  ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), (zModGtAdd u Δ).MvPolynomialEvalCondition ∧ (zModGtAdd u Δ).asIdealEqP = k ∧
    (∀ z ∈ u.aevalEqAlgebraMap univ, x z φ = z.1 ∧ x z f = z.2) ∧ (∀ y, (∀ z ∈ u.aevalEqAlgebraMap univ, x z y = 0) → y = 0) ∧
    ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.aevalEqAlgebraMap univ, h z = x z y) ↔
      (zModGtAdd u Δ).MvPolynomialEvalCondition_3 h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.aevalEqAlgebraMap (ball β r), ‖h z‖ ≤ M

def SubalgebraCoeffConditionCondition_3 : Prop := ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : B) (u : ComputableIrreducibleCondition k d) (D : ℂ[X]) (β : ℂ), OrderEncardCondition B γ →
  0 < k → CoeffCondition_2 k φ.1 → CoeffCondition_2 (k + 1) f.1 → existsMvPolynomialAeval_2 u.1 φ f = 0 → IsIntegrallyClosed B → IsAlgClosedCondition k φ D →
  u.CardConnectedComponentsCondition β (pts φ β).ncard ∧ D.rootMultiplicity β + (pts φ β).ncard = k ∧ ∀ x ∈ pts φ β, ∀ x' ∈ pts φ β, x ≠ x' →
    ∀ (h : Fin k → B), ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.aevalEqAlgebraMap (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.aevalEqAlgebraMap (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.aevalEqAlgebraMap (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - x (h a)‖ < ε ∧ ‖w' (h a) - x' (h a)‖ < ε

def SubalgebraIsIntegrallyClosed_2 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k d : ℕ) (φ f : A) (u : ComputableIrreducibleCondition k d), OrderEncardCondition A γ → 0 < k →
  CoeffConditionCondition φ f u → (u.SubMatrixLowRelEqCases ↔ IsIntegrallyClosed A) ∧ ((orderEqLeadingCoeff u.2).Separable → u.ValuationCondition) ∧
    (IsIntegrallyClosed A → (∀ β, k ≤ (pts φ β).ncard + 1) → u.ValuationCondition)

def MvPolynomialTotalDegreeCondition_8 : Prop := ∀ (ι V : Type) [AddCommGroup V] [Module ℂ V] (e : Module.Basis ι ℂ V) (K₀ : Subfield ℂ)
  (K₁ : IntermediateField K₀ ℂ) (W : Set V) (s : Finset ι) (i₀ : ι) (a : s → ℂ) (c : ℕ), AlgebraicIndependent K₀ a →
  (∀ w ∈ W, ∀ i, e.repr w i ∈ K₁) → Algebra.trdeg K₀ K₁ < c → c ≤ Module.rank ℂ (V ⧸ Submodule.span ℂ W) →
  Submodule.span ℂ W ⊔ Submodule.span ℂ (e '' s) = ⊤ → e i₀ + ∑ i : s, a i • e i ∉ Submodule.span ℂ W

def SubalgebraIsIntegrallyClosed : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A) (β : ℂ), BijectiveOfRealCondition φ b →
  IsIntegrallyClosed A → (∀ x x' : A →ₐ[ℂ] ℂ, Module.rank ℂ (A ⧸ RingHom.ker x ^ 3) = 3 ∧
    Module.rank ℂ (A ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = 4) ∧ ((pts φ β).ncard + 1 < k → ∃ x x' : A →ₐ[ℂ] ℂ,
      φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 3 ∨ φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2)

def IsAdmissibleIsIntegrallyClosed_2 : Prop := ∀ (g k : ℕ) (C : MvPolynomialPolynomialConstBallData ℂ g), C.IsAdmissibleImpl → IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k →
  ∃ φ : C.ring, CoeffCondition_2 k φ.1 ∧ ∀ β, k ≤ (pts φ β).ncard + 1

def SubalgebraRankCondition : Prop := ∀ (g : ℕ) (A : Subalgebra ℂ ℂ[X]), Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g →
  {t : ℂ | ∀ y : ℂ[X], (∀ z, y * z ∈ A) → y.eval t = 0}.Subsingleton → ∃ t : ℂ, ∀ j ≥ 2 * g, (X - C t) ^ j ∈ A

def arithmeticInProof_45 (A B : Subalgebra ℂ ℂ⸨X⸩) : Set (A →ₐ[ℂ] ℂ) := {x | ∀ y : A, (∀ z ∈ B, y.1 * z ∈ A) → x y = 0}

def EvenLatticeCondition : Prop := ∀ (g k : ℕ) (C : MvPolynomialPolynomialConstBallData ℂ g) (B : Subalgebra ℂ ℂ⸨X⸩), C.IsAdmissibleImpl → IsCompositumAlgebraMapCondition C.ring B →
  2 * g + 2 ≤ k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
    φ.1 = shift C k a → InjOn (fun x => x φ) (arithmeticInProof_45 C.ring B)

def AddSubmonoidIsOpenIsOpenAnalyticOn {g k d : ℕ} (C : ℂ → MvPolynomialPolynomialConstBallData ℂ g) (a : Fin k → ℂ) (u : ℂ → ComputableIrreducibleCondition k d) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).cardLeDistBound = (C 0).cardLeDistBound ∧
    (C s).IsAdmissibleImpl ∧ ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → CoeffConditionCondition φ f (u s)

def FramesImpl : Prop := ∀ (g k d : ℕ) (C : ℂ → MvPolynomialPolynomialConstBallData ℂ g) (a : Fin k → ℂ) (u : ℂ → ComputableIrreducibleCondition k d) (β : ℂ) (φ f : (C 0).ring),
  0 < k → 2 * g ≤ k → AddSubmonoidIsOpenIsOpenAnalyticOn C a u → φ.1 = shift (C 0) k a → f.1 = (C 0).f (k + 1) →
  ∃ (b : ℂ × ℂ × ℂ → Fin k → ℂ) (h : Fin k → (C 0).ring), ComputableIrreducibleCondition.OrthonormalCondition u β b ∧
    ∀ w : (C 0).ring →ₐ[ℂ] ℂ, ((u 0).F (w φ)).Separable → ∀ i, b (0, w φ, w f) i = w (h i)

def IsCompactIndLinearIndependentYData : Prop := ∀ (g k d : ℕ) (C : ℂ → MvPolynomialPolynomialConstBallData ℂ g) (a : Fin k → ℂ) (u : ℂ → ComputableIrreducibleCondition k d) (B : Subalgebra ℂ ℂ⸨X⸩), 0 < k →
  2 * g ≤ k → d + 1 = 2 * g + k → AddSubmonoidIsOpenIsOpenAnalyticOn C a u → IsCompositumAlgebraMapCondition (C 0).ring B →
  (∀ φ : (C 0).ring, φ.1 = shift (C 0) k a → InjOn (fun x => x φ) (arithmeticInProof_45 (C 0).ring B)) → ComputableIrreducibleCondition.TopologicalSpaceCondition u → (C 0).notInPrime

def NotInPrimeIsAdmissibleCondition : Prop := ∀ (g k d N : ℕ) (e : ℤ) (C C' : ℂ → MvPolynomialPolynomialConstBallData ℂ g) (a : Fin k → ℂ) (y : ℂ → ComputableIrreducibleCondition k d),
  2 * g + 2 ≤ k → d + 1 = 2 * g + k → IdealMvPolynomialCutMoveData C N e C' → ¬ (C' 0).notInPrime → (∀ s, (C s).IsAdmissibleImpl ∧ (y s).ValuationCondition ∧
    ∀ φ f : (C s).ring, φ.1 = shift (C s) k a → f.1 = (C s).f (k + 1) → CoeffConditionCondition φ f (y s)) →
  ∃ u, ComputableIrreducibleCondition.IdealMvPolynomialCutMoveData y N (-e) u ∧ ¬ ComputableIrreducibleCondition.TopologicalSpaceCondition u ∧ ((u 0).SubMatrixLowRelEqCases ↔ IsIntegrallyClosed (C' 0).ring)

def IsDomainCharZeroCondition_8 : Prop := ∀ (g k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : MvPolynomialPolynomialConstBallData R g),
  C.IsAdmissibleImpl → C.SmoothImpl → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → ∃ (a : Fin k → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ)
    (φ f : (C.map ρ).ring) (u : ComputableIrreducibleCondition k d), ρ h ≠ 0 → φ.1 = shift (C.map ρ) k (fun j => a j) → CoeffConditionCondition φ f u → u.ValuationCondition

structure DegreeMvPolynomialCondition : Prop where
  countInProof_4 : CountImpl.TopologicalSpaceElimCondition
  countInProof_6 : CountImpl.CardDifferentiableAtCondition

def ArithmeticCondition_529 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition

def ArithmeticCondition_354 : Prop := IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition → SubalgebraCoeffConditionCondition_2

def ArithmeticCondition_38 : Prop := CardInjectiveSupportMonomialPrimes → ModelSubmoduleCondition

def ArithmeticCondition_124 : Prop := SubalgebraCoeffConditionCondition → SubalgebraCoeffConditionCondition_2 → BelowFinsuppCondition

def ArithmeticCondition_535 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition → SubalgebraCoeffConditionCondition_2 → ModelSubmoduleCondition → BelowFinsuppCondition → IsAdmissibleCoeffConditionCondition_2

def ArithmeticCondition_493 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition → SubalgebraCoeffConditionCondition_2 → ModelSubmoduleCondition → BelowFinsuppCondition → IsAdmissibleCoeffConditionCondition

def LiftConeConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → MvPolynomialDenCondition

def ArithmeticCondition_476 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition → SubalgebraCoeffConditionCondition_2 → IsAdmissibleCoeffConditionCondition_2 → MvPolynomialDenCondition → SubalgebraIsAdmissibleCondition

def LiftPairCondition_2 : Prop := ModelCondition → SubalgebraCoeffConditionCondition → IsAlgClosedAlgebraMapCondition

def ModelConditionCondition_11 : Prop := ModelCondition → DegreeMvPolynomialCondition → TopologicalSpaceContinuousOn → SubalgebraCoeffConditionCondition → SubalgebraCoeffConditionCondition_2 → IsAlgClosedAlgebraMapCondition → SubalgebraCoeffConditionCondition_3

def ArithmeticCondition_560 : Prop := IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition_2 → SubalgebraCoeffConditionCondition_3 → SubalgebraIsIntegrallyClosed_2

def ArithmeticCondition_441 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition → MvPolynomialTotalDegreeCondition_8 → SubalgebraIsIntegrallyClosed → IsAdmissibleIsIntegrallyClosed_2

def ArithmeticCondition_109 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition → SubalgebraCoeffConditionCondition_2 → EvenLatticeCondition

def TowerConditionTowerCondition : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition → SubalgebraCoeffConditionCondition_2 → IsAdmissibleCoeffConditionCondition → MvPolynomialDenCondition → FramesImpl

def FramesCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition_2 → SubalgebraCoeffConditionCondition_3 → SubalgebraRankCondition → FramesImpl → IsCompactIndLinearIndependentYData

def ArithmeticCondition_152 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraIsAdmissibleCondition → ModelRedGradeData → SubalgebraIsIntegrallyClosed_2 → EvenLatticeCondition → IsCompactIndLinearIndependentYData → NotInPrimeIsAdmissibleCondition

def ArithmeticCondition_142 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraCoeffConditionCondition_2 → IsAdmissibleCoeffConditionCondition_2 → SubalgebraIsAdmissibleCondition → SubalgebraIsIntegrallyClosed_2 →
    IsAdmissibleIsIntegrallyClosed_2 → IsDomainCharZeroCondition_8

def ArithmeticCondition_172 : Prop := CardInjectiveSupportMonomialPrimes → IsAdmissibleSubalgebraCondition → SubalgebraIsAdmissibleCondition → NotInPrimeIsAdmissibleCondition → IsDomainCharZeroCondition_8 → TopologicalSpaceIsPreconnected_3 →
    IsDomainCharZeroCondition_2

structure BirationalData : Prop where
  leadingInProof : CardInjectiveSupportMonomialPrimes
  leadingInProof_2 : SubalgebraCoeffConditionCondition
  toAlgebraSubtype : ModelRedGradeData
  avoid : MvPolynomialTotalDegreeCondition_8
  degenerate : SubalgebraIsIntegrallyClosed
  leadingInProof_4 : SubalgebraRankCondition
  arithmeticCondition_3 : ArithmeticCondition_529
  arithmeticCondition_6 : ArithmeticCondition_354
  lattice : ArithmeticCondition_38
  leading : ArithmeticCondition_124
  arithmeticCondition_16 : ArithmeticCondition_535
  arithmeticCondition_18 : ArithmeticCondition_493
  family : LiftConeConditionCondition_3
  arithmeticCondition_11 : ArithmeticCondition_476
  submoduleField_2 : LiftPairCondition_2
  leadingInProof_3 : ModelConditionCondition_11
  arithmeticCondition_9 : ArithmeticCondition_560
  arithmeticCondition_25 : ArithmeticCondition_441
  mvPolynomialInProof_17 : ArithmeticCondition_109
  frames : TowerConditionTowerCondition
  differentiableOnIdentity_2 : FramesCondition_3
  arithmeticCondition_28 : ArithmeticCondition_152
  arithmeticCondition_30 : ArithmeticCondition_142
  filterTop : ArithmeticCondition_172

theorem BirationalData.top (s : BirationalData) (l : ModelCondition) (e : DegreeMvPolynomialCondition) (b : TopologicalSpaceContinuousOn) (t : TopologicalSpaceIsPreconnected_3) :
    IsDomainCharZeroCondition_2 := by
  have arithmeticCondition_3 := s.arithmeticCondition_3 s.leadingInProof
  have arithmeticCondition_6 := s.arithmeticCondition_6 arithmeticCondition_3 s.leadingInProof_2
  have lattice := s.lattice s.leadingInProof
  have leading := s.leading s.leadingInProof_2 arithmeticCondition_6
  have arithmeticCondition_16 := s.arithmeticCondition_16 s.leadingInProof arithmeticCondition_3 s.leadingInProof_2 arithmeticCondition_6 lattice leading
  have arithmeticCondition_18 := s.arithmeticCondition_18 s.leadingInProof arithmeticCondition_3 s.leadingInProof_2 arithmeticCondition_6 lattice leading
  have family := s.family s.leadingInProof
  have arithmeticCondition_11 := s.arithmeticCondition_11 s.leadingInProof arithmeticCondition_3 s.leadingInProof_2 arithmeticCondition_6 arithmeticCondition_16 family
  have submoduleField_2 := s.submoduleField_2 l s.leadingInProof_2
  have leadingInProof_3 := s.leadingInProof_3 l e b s.leadingInProof_2 arithmeticCondition_6 submoduleField_2
  have arithmeticCondition_9 := s.arithmeticCondition_9 arithmeticCondition_3 arithmeticCondition_6 leadingInProof_3
  have arithmeticCondition_25 := s.arithmeticCondition_25 s.leadingInProof arithmeticCondition_3 s.leadingInProof_2 s.avoid s.degenerate
  have mvPolynomialInProof_17 := s.mvPolynomialInProof_17 s.leadingInProof arithmeticCondition_3 s.leadingInProof_2 arithmeticCondition_6
  have frames := s.frames s.leadingInProof arithmeticCondition_3 s.leadingInProof_2 arithmeticCondition_6 arithmeticCondition_18 family
  have differentiableOnIdentity_2 := s.differentiableOnIdentity_2 s.leadingInProof arithmeticCondition_3 arithmeticCondition_6 leadingInProof_3 s.leadingInProof_4 frames
  have arithmeticCondition_28 := s.arithmeticCondition_28 s.leadingInProof arithmeticCondition_3 arithmeticCondition_11 s.toAlgebraSubtype arithmeticCondition_9 mvPolynomialInProof_17 differentiableOnIdentity_2
  have arithmeticCondition_30 := s.arithmeticCondition_30 s.leadingInProof arithmeticCondition_3 arithmeticCondition_6 arithmeticCondition_16 arithmeticCondition_11 arithmeticCondition_9 arithmeticCondition_25
  have filterTop := s.filterTop s.leadingInProof arithmeticCondition_3 arithmeticCondition_11 arithmeticCondition_28 arithmeticCondition_30 t
  exact filterTop

end Arithmetic.MilnorWood.PointedCurveAlgebra
