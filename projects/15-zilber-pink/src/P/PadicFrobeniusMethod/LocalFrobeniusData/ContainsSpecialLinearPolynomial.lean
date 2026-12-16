import P.PureShimuraVarieties.LieLattices.UY2

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : valuationSubringInProof p} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {M : ℕ} (a : EtaleCoordinates v C s M) (b : EtaleCoordinates v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (subringInProof_3 : (B →+* v.V) → MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def EvalDistinctExpSymCondition (k e : ℕ) (i : Fin (C.r 3)) (𝓗 : Set (FlipCondition D.n ℚ)) : Prop :=
  ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
    (∀ x y E, a.subringInProof_3 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ subringInProof_3 x' y β) ∧
    (∀ x' y E, a.subringInProof_3 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', subringInProof_3 x' y β' ↔ ∃ γ ∈ D.subMembership 3, β' = isAlgebraicIff γ.1 * β) ∧
    (∀ x' y β, subringInProof_3 x' y β → ∀ l, (x' (g l) : ℂ) * (D.castGt (idealEqFinrank β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (algebraicIndependentEqZero β y) l) ∧
    ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
def ForAllDataStdCondition (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → FlipCondition s.N b.R),
  (∀ x' ψ y β E E', subringInProof_3 x' y β → a.subringInProof_3 (x'.comp ι) y E → b.subringInProof_3 ψ (algebraicIndependentEqZero β y) E' →
    ((p : ℂ) ^ e) • (E' * idealEqFinrank β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → AddSubgroupMonoEqZeroOfNegEqZeroOf c ∧ FrameMatrixCondition s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
variable (v C s) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l)
structure EtaleCoordinatesMeetSubringXData (δ : FlipCondition D.n ℚ) (𝒜 : ∀ M, Set (EtaleCoordinates v C s M))
    (Φ : ∀ {M} (a : EtaleCoordinates v C s M), (a.R →+* a.R) → FlipCondition s.N a.R) : Prop extends EtaleCoordinatesStabSubringUData v C s H δ 𝒜 Φ where
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.subringInProof_3 x y E → b.subringInProof_3 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.subringInProof_3 x'' y E''
  stabInProof_20 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, OverSpecOpensData a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ subringInProof_3 e g, EvalDistinctExpSymCondition a ι subringInProof_3 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', OverSpecOpensData b i' f' → ForAllDataStdCondition a b ι subringInProof_3 g i' f'
def ContainsSpecialLinearPolynomial (S : EvenAevalIdentityValuationData) : Prop := ∀ D c 𝔱, ContainsSpecialLinearImpl D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ ChevalleyGroups.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : valuationSubringInProof p, (∀ M ∈ ActValidCondition D.n p, ValuationSubringIdealCondition v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, SubMembershipCoprimeRedUData v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, EtaleCoordinatesMeetSubringXData v (S.C D) s H δ 𝒜 Φ))

end PureShimura.matrixInProof_3
