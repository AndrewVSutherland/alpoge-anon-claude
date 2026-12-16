import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Int.Star
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import P.ExplicitAbelianVarieties.ThetaFunctions.RangeIdentity

section

namespace ExplicitBounds.GroundNumberFieldCondition

open Matrix

theorem existsAddMonoidEnd_3 {A G Γ : Type} [AddCommGroup A] [AddCommGroup G] [Group Γ]
    {L : AddSubgroup A}
    (π : A →+ G) (hk : π.ker ≤ L) (α : Γ → G →+ G) (h1 : ∀ y, α 1 y = y)
    (hm : ∀ g g' y, α (g * g') y = α g (α g' y))
    (ex : ∀ g a, ∃ a', α g (π a) = π a' ∧ (a ∈ L → a' ∈ L)) :
    ∃ Φ : Γ →* AddMonoid.End (A ⧸ L), ∀ g (a a' : A), α g (π a) = π a' → Φ g a = a' := by
  choose r r1 r2 using ex
  have k : ∀ {a a' : A}, π a = π a' → (a : A ⧸ L) = a' := fun e =>
    QuotientAddGroup.eq_iff_sub_mem.2 (hk (by rw [AddMonoidHom.mem_ker, map_sub, e, sub_self]))
  let φ : Γ → AddMonoid.End (A ⧸ L) := fun g => QuotientAddGroup.lift L
    (AddMonoidHom.mk' (fun a => (r g a : A ⧸ L)) fun a b =>
      k (by rw [map_add, ← r1, ← r1, ← r1, map_add, map_add]))
    fun a ha => (QuotientAddGroup.eq_zero_iff _).2 (r2 g a ha)
  have e : ∀ g (a a' : A), α g (π a) = π a' → φ g a = a' :=
    fun g a a' h => k ((r1 g a).symm.trans h)
  refine ⟨⟨⟨φ, AddMonoidHom.ext fun y => ?_⟩, fun g g' => AddMonoidHom.ext fun y => ?_⟩, e⟩ <;>
    induction y using QuotientAddGroup.induction_on with | H a => ?_
  · exact e 1 a a (h1 _)
  · exact (e _ a _ (by rw [hm, r1, r1])).trans (e g _ _ (r1 g _)).symm

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

open Matrix MvPolynomial
section

theorem coprimeDvdPow {r : ℕ} (A : ℕ) (hA : A ≠ 0) :
    ∃ k c, c.Coprime r ∧ A ∣ c * r ^ k := by
  induction A using Nat.strong_induction_on with
  | _ A ih =>
    by_cases h : A.Coprime r
    · exact ⟨0, A, h, by simp⟩
    obtain ⟨B, hB⟩ := Nat.gcd_dvd_left A r
    have constantZeroImpl : B ≠ 0 := by rintro rfl; exact hA hB
    have : 1 < A.gcd r := lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hA))
      (Ne.symm h)
    obtain ⟨k, c, h₁, h₂⟩ := ih B (by nlinarith [Nat.pos_of_ne_zero constantZeroImpl]) constantZeroImpl
    refine ⟨k + 1, c, h₁, ?_⟩
    rw [hB, pow_succ, ← mul_assoc, mul_comm (A.gcd r)]
    exact mul_dvd_mul h₂ (Nat.gcd_dvd_right A r)

end

end ExplicitBounds.GroundNumberFieldCondition

end

section

section
open ExplicitBounds.AbelianVarietyImpl
namespace ExplicitBounds.GroundNumberFieldCondition

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {σ τ : RingAut ℂ}
variable {w : B.X ⟶ B.X}

theorem existsAlgebraicClosure (e : algebraicClosureInProof →+* ℂ) {K : intermediateFieldAlgebraicClosure_2} {σ : RingAut ℂ}
    (hσ : ∀ x ∈ K, σ (e x) = e x) :
    ∃ g : algebraicClosureInProof_2 K, ∀ x, σ (e x) = e (g.1 x) := by
  have : IsAlgClosure ℚ algebraicClosureInProof := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraicClosureInProof := IsAlgClosure.isGalois ℚ algebraicClosureInProof
  let _ : Algebra algebraicClosureInProof ℂ := e.toAlgebra
  have : IsScalarTower ℚ algebraicClosureInProof ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : algebraicClosureInProof →ₐ[ℚ] ℂ := (σ.toRingHom.comp e).toRatAlgHom
  have k : ∀ x, σ (e x) = e (ψ.restrictNormal' algebraicClosureInProof x) := fun x =>
    (ψ.restrictNormal_commutes algebraicClosureInProof x).symm
  exact ⟨⟨(ψ.restrictNormal' algebraicClosureInProof).toRingEquiv, fun x hx =>
    e.injective ((k x).symm.trans (hσ x hx))⟩, k⟩

theorem algebraMapIdentity_74 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    (σ : ℂ →+* ℂ).comp (e.comp (algebraMap M algebraicClosureInProof)) = e.comp (algebraMap M algebraicClosureInProof) :=
  RingHom.ext fun z => hσ z z.2

end ExplicitBounds.GroundNumberFieldCondition

end

namespace ExplicitBounds.GroundNumberFieldCondition

open NumberField IntermediateField
section
variable (k : Type) [Field k] [NumberField k] [Algebra k algebraicClosureInProof]

theorem isGaloisAlgebraicClosure : IsGalois k algebraicClosureInProof := by
  have : Algebra.IsAlgebraic ℚ algebraicClosureInProof := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k algebraicClosureInProof := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k algebraicClosureInProof

instance : SMulCommClass (algebraicClosureInProof ≃ₐ[k] algebraicClosureInProof) (𝓞 k) (𝓞 algebraicClosureInProof) :=
  ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k algebraicClosureInProof a * x) = algebraMap k algebraicClosureInProof a * g x
  rw [map_mul, g.commutes])⟩

theorem isInvariantEquivAlgebraicClosure_2 :
    Algebra.IsInvariant (𝓞 k) (𝓞 algebraicClosureInProof) (algebraicClosureInProof ≃ₐ[k] algebraicClosureInProof) := ⟨fun x hx => by
  have := isGaloisAlgebraicClosure k
  have h1 : (x : algebraicClosureInProof) ∈ (⊥ : IntermediateField k algebraicClosureInProof) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k algebraicClosureInProof).toIntAlgHom
      (algebraMap k algebraicClosureInProof).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k algebraicClosureInProof q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem algebraicClosureIff (P Q : Ideal (𝓞 algebraicClosureInProof)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : algebraicClosureInProof ≃ₐ[k] algebraicClosureInProof, ∀ x : 𝓞 algebraicClosureInProof, x ∈ Q ↔ g • x ∈ P := by
  have := isGaloisAlgebraicClosure k
  have := isInvariantEquivAlgebraicClosure_2 k
  let _ : TopologicalSpace (𝓞 algebraicClosureInProof) := ⊥
  have : DiscreteTopology (𝓞 algebraicClosureInProof) := ⟨rfl⟩
  have : ContinuousSMul (algebraicClosureInProof ≃ₐ[k] algebraicClosureInProof) (𝓞 algebraicClosureInProof) :=
    continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : algebraicClosureInProof) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := algebraicClosureInProof ≃ₐ[k] algebraicClosureInProof) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

end

end ExplicitBounds.GroundNumberFieldCondition

section
open ExplicitBounds.AbelianVarietyImpl
namespace ExplicitBounds.GroundNumberFieldCondition

open CategoryTheory AlgebraicGeometry Matrix
variable {p : Fin 6 → ℂ × ℂ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {σ τ : RingAut ℂ}

theorem existsRingAut (e : algebraicClosureInProof →+* ℂ) (g : RingAut algebraicClosureInProof) :
    ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact existsRingAut_3 e g

theorem countableAlgebraicClosure_2 : Countable algebraicClosureInProof :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ algebraicClosureInProof).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem gMembership_20 {ι : Type} [Countable ι] (S₀ : Finset algebraicClosureInProof)
    (C : ι → Set (algebraicClosureInProof_2 M))
    (h₁ : ∀ g : algebraicClosureInProof_2 M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : algebraicClosureInProof_2 M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset algebraicClosureInProof,
      ∀ g' : algebraicClosureInProof_2 M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : algebraicClosureInProof_2 M) (S : Finset algebraicClosureInProof), (∀ z ∈ S₀, g₀.1 z = z) ∧
      ∀ g : algebraicClosureInProof_2 M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := countableAlgebraicClosure_2
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × algebraicClosureInProof)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : algebraicClosureInProof_2 M // ∀ z ∈ S₀, g.1 z = z} × Finset algebraicClosureInProof),
      ∃ y : {g : algebraicClosureInProof_2 M // ∀ z ∈ S₀, g.1 z = z} × Finset algebraicClosureInProof, x.2 ⊆ y.2 ∧
        (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : algebraicClosureInProof_2 M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 continuousLinearMapInProof
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 f3Impl f4 using st
  let x : ℕ → {g : algebraicClosureInProof_2 M // ∀ z ∈ S₀, g.1 z = z} × Finset algebraicClosureInProof :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (f3Impl _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : algebraicClosureInProof => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have triImpl : ∀ a b c, ∃ g : RingAut algebraicClosureInProof, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : algebraicClosureInProof →+* algebraicClosureInProof :=
    ⟨⟨⟨G, (triImpl 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (triImpl a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (triImpl 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (triImpl a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : algebraicClosureInProof_2 M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have g0Impl : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g g0Impl
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine f4 n (x n) g g0Impl (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end ExplicitBounds.GroundNumberFieldCondition

end

namespace ExplicitBounds.GroundNumberFieldCondition

open Complex ComplexConjugate

variable {κ N : ℕ}
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)] {φ : ∀ j, ℂ → d j → ℂ}
section

theorem xIdentity_109 (ι : algebraicClosureInProof →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, ι y = x := by
  obtain ⟨p, p0, hp⟩ := h
  refine (IsAlgClosed.splits (p.map (algebraMap ℚ algebraicClosureInProof))).mem_range_of_isRoot
    (Polynomial.map_ne_zero p0) ?_
  rwa [Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap]

end

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

open Complex ComplexConjugate

theorem xIdentity_10 (e : algebraicClosureInProof →+* ℂ) {x : ℂ} (h : IsAlgebraic ℚ x) :
    ∃ y, e y = x := by
  let _ : Algebra algebraicClosureInProof ℂ := e.toAlgebra
  have : IsScalarTower ℚ algebraicClosureInProof ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h1 : IsIntegral algebraicClosureInProof x := (h.tower_top algebraicClosureInProof).isIntegral
  exact minpoly.mem_range_of_degree_eq_one algebraicClosureInProof x
    (IsAlgClosed.degree_eq_one_of_irreducible algebraicClosureInProof (minpoly.irreducible h1))

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

variable {p : ℕ} [Fact p.Prime] {Ω Ω' : Type} [Field Ω] [Field Ω'] {e : algebraicClosureInProof →+* Ω}
variable [IsAlgClosed Ω]

private theorem existsRingAutMvPolynomial [Algebra algebraicClosureInProof Ω] {s : Set Ω}
    (hs : IsTranscendenceBasis algebraicClosureInProof ((↑) : s → Ω))
    (τ : MvPolynomial s algebraicClosureInProof ≃+* MvPolynomial s algebraicClosureInProof) : ∃ ψ : RingAut Ω, ∀ q,
      ψ (MvPolynomial.aeval ((↑) : s → Ω) q) = MvPolynomial.aeval ((↑) : s → Ω) (τ q) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω (hs.1.aevalEquiv.symm.toRingEquiv.trans
    (τ.trans hs.1.aevalEquiv.toRingEquiv)), fun q => ?_⟩
  rw [← hs.1.algebraMap_aevalEquiv, ← hs.1.algebraMap_aevalEquiv,
    IsAlgClosure.equivOfEquiv_algebraMap]
  simp

theorem existsRingAut_4 (e : algebraicClosureInProof →+* Ω) (σ : RingAut algebraicClosureInProof) :
    ∃ ψ : RingAut Ω, ∀ a, ψ (e a) = e (σ a) := by
  let := e.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis algebraicClosureInProof Ω
  obtain ⟨ψ, h⟩ := existsRingAutMvPolynomial hs (MvPolynomial.mapEquiv s σ)
  exact ⟨ψ, fun a => by simpa using! h (MvPolynomial.C a)⟩

end ExplicitBounds.GroundNumberFieldCondition

namespace ExplicitBounds.GroundNumberFieldCondition

variable {p : ℕ} [Fact p.Prime]

theorem existsRingAutAlgebraicClosure {Ω : Type} [Field Ω] [CharZero Ω]
    (e e' : algebraicClosureInProof →+* Ω) :
    ∃ σ : RingAut algebraicClosureInProof, ∀ z, e (σ z) = e' z := by
  have : IsAlgClosure ℚ algebraicClosureInProof := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraicClosureInProof := IsAlgClosure.isGalois ℚ algebraicClosureInProof
  let _ : Algebra algebraicClosureInProof Ω := e.toAlgebra
  have : IsScalarTower ℚ algebraicClosureInProof Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨(e'.toRatAlgHom.restrictNormal' algebraicClosureInProof).toRingEquiv,
    fun z => e'.toRatAlgHom.restrictNormal_commutes algebraicClosureInProof z⟩

end ExplicitBounds.GroundNumberFieldCondition

end
