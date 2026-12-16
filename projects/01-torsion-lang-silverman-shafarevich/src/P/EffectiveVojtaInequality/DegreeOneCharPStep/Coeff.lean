import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.EffectiveVojtaInequality.DegreeOneCharPStep.Bottom
import P.FixedDegreeWittMethod.CharacteristicPElimination.RenameElimInr

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V Arithmetic.WittVectorMethod.RationalPointInProof
open Arithmetic.V.DegreeOneTransfer (specialize XIdentityGetCondition LeadInlCarrier InrInlCarrier)
open Arithmetic.V.EffectiveForm (Bounded)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Fintype (card)
open Arithmetic.AllDegreesForm
open Arithmetic.V.DegreeOneTransfer.DenCofCondition (grpOverInr coeffIdentity_9 submoduleDepMembership submoduleDepMembership_2 qMemDep
  pMemSubmoduleDep)

variable {γ ι ζ φ μ κ : Type} [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ]

def coeffInProof_14 (p : ℕ) (n : ℕ) {S : Type} [CommRing S] (w : WittVector p S) : S := w.coeff 0 ^ p ^ (n - 1)

private def inlInr_82 (j : μ) (f : φ) (b : Bool) :
    Option ζ → ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ)
  | none => .inl (.inr (j, .inl (f, if b then 1 else 0)))
  | some i => .inr (j, some (f, b, i))

omit [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] in
private theorem injectiveInlInr_2 (j : μ) (f : φ) (b : Bool) :
    Function.Injective (inlInr_82 (ι := ι) (ζ := ζ) j f b) := by
  rintro (_ | a) (_ | c) h <;> simp_all [inlInr_82]

private def subInProof_85 (p : ℕ) [Fact p.Prime] (n : ℕ) (j : μ) (c : Fin 4) (b : Bool)
    (R' : φ → MatrixCoeffCarrier (PrimeFieldClosure p) n (Option ζ)) :
    MatrixCoeffCarrier (PrimeFieldClosure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) :=
  ∑ f, grpOverInr p (PrimeFieldClosure p) n (.inl (.inr (j, .inl (f, c)))) * pull p (PrimeFieldClosure p) n (inlInr_82 j f b) (R' f)

theorem wittVectorEqCoeff_17 (relativeFormAvoidsCenters : WittTaylorExpansion.PrimeCharPCondition_8) (p : ℕ) [Fact p.Prime] (n k : ℕ) (hn : 0 < n) (j : μ)
    (R : φ → MatrixCoeffCarrier (PrimeFieldClosure p) n ζ) (hR : ∀ f, R f ∈ submoduleDep p _ _ 1 k) (τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ → ℝ) (s s' : ℝ)
    (hτ : 0 ≤ s ∧ ∀ f, τ (.inl (.inr (j, .inl (f, 1)))) ≤ s ∧ τ (.inl (.inr (j, .inl (f, 2)))) ≤ s' ∧
      ∀ i, τ (.inr (j, some (f, true, i))) ≤ s) :
    ∃ P Q : MatrixCoeffCarrier (PrimeFieldClosure p) n ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ),
      P ∈ submoduleDep p _ _ τ (τ (.inl (.inr (j, .inr 1))) + s' + (n * k : ℕ) * s) ∧
      P ∈ submoduleDep p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧ Q ∈ submoduleDep p _ _ 1 ((n * k + 2 : ℕ) : ℝ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p] (x : Pt p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) S) (Z : φ → ζ → WittVector p S),
        (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
        ev (PrimeFieldClosure p) _ x P = coeffInProof_14 p n (x (.inl (.inr (j, .inr 1)))) * ∑ f, coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) ∧
        ev (PrimeFieldClosure p) _ x Q = ∑ f, coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, 3))))) *
            coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) +
          coeffInProof_14 p n (x (.inr (j, none))) * ∑ f, coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, 2))))) *
            coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, 1))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) := by
  have hpf : InjectiveSubmoduleDepCondition p (PrimeFieldClosure p) n := Arithmetic.WittVectorMethod.CharPElimination.primeCharP_2 p (PrimeFieldClosure p) n
  choose R' hR' using fun f => relativeFormAvoidsCenters p (PrimeFieldClosure p) ζ n k (R f) hn (hR f)
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hpull1 : ∀ f b, pull p (PrimeFieldClosure p) n (inlInr_82 (ι := ι) j f b) (R' f) ∈ submoduleDep p _ _ 1 ((n * k : ℕ) : ℝ) :=
    fun f b => (hpf _ (injectiveInlInr_2 j f b)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hR' f).1)
  have hInrMembership : ∀ c b, subInProof_85 (ι := ι) p n j c b R' ∈ submoduleDep p _ _ 1 (1 + ((n * k : ℕ) : ℝ)) := fun c b =>
    Submodule.sum_mem _ fun f _ => mulMemDep (submoduleDepMembership_2 hn _) (hpull1 f b)
  have hPullMembership : ∀ f, pull p (PrimeFieldClosure p) n (inlInr_82 (ι := ι) j f true) (R' f) ∈
      submoduleDep p _ _ τ (s * ((n * k : ℕ) : ℝ)) :=
    fun f => (hpf _ (injectiveInlInr_2 j f true)).1 τ _ _ (pMemSubmoduleDep (fun o => by
      cases o with
      | none => simpa [inlInr_82] using (hτ.2 f).1
      | some i => exact (hτ.2 f).2.2 i) (hR' f).1)
  have hvalImpl : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
      (x : Pt p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ f b, ev (PrimeFieldClosure p) _ x (pull p (PrimeFieldClosure p) n (inlInr_82 j f b) (R' f)) =
        coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx f b
    rw [(hpf _ (injectiveInlInr_2 j f b)).2.2.1 S x]
    have he : x ∘ inlInr_82 j f b =
        fun o : Option ζ => o.elim 1 (Z f) * x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) := by
      funext o
      cases o with
      | none => simp [inlInr_82]
      | some i => simp only [Function.comp_apply, inlInr_82, Option.elim_some]; rw [hx, mul_comm]
    rw [he, (hR' f).2 S _ (Z f)]
    rfl
  have hEquivPerm : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p]
      (x : Pt p ((Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × InrInlCarrier ζ φ) S) (Z : φ → ζ → WittVector p S),
      (∀ f (b : Bool) i, x (.inr (j, some (f, b, i))) = x (.inl (.inr (j, .inl (f, if b then 1 else 0)))) * Z f i) →
      ∀ c b, ev (PrimeFieldClosure p) _ x (subInProof_85 p n j c b R') = ∑ f, coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, c))))) *
        coeffInProof_14 p n (x (.inl (.inr (j, .inl (f, if b then 1 else 0))))) ^ (n * k) * ev (PrimeFieldClosure p) _ (Z f) (R f) := by
    intro S _ _ _ x Z hx c b
    simp only [subInProof_85, map_sum, map_mul, coeffIdentity_9 hn, hvalImpl S x Z hx, mul_assoc]
    rfl
  refine ⟨grpOverInr p (PrimeFieldClosure p) n (.inl (.inr (j, .inr 1))) * subInProof_85 p n j 2 true R',
    subInProof_85 p n j 3 false R' + grpOverInr p (PrimeFieldClosure p) n (.inr (j, none)) * subInProof_85 p n j 2 true R', ?_, ?_, ?_, ?_⟩
  · refine qMemDep (mulMemDep (submoduleDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulMemDep (qMemDep (submoduleDepMembership hn τ _) (hτ.2 f).2.1) (hPullMembership f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulMemDep (submoduleDepMembership_2 hn _) (hInrMembership 2 true)) (by push_cast; linarith)
  · exact add_mem (qMemDep (hInrMembership 3 false) (by push_cast; linarith))
      (qMemDep (mulMemDep (submoduleDepMembership_2 hn _) (hInrMembership 2 true)) (by push_cast; linarith))
  · intro S _ _ _ x Z hx
    have h1 := hEquivPerm S x Z hx 2 true
    have h0 := hEquivPerm S x Z hx 3 false
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h0
    refine ⟨?_, ?_⟩
    · rw [map_mul, coeffIdentity_9 hn, h1]
      rfl
    · rw [map_add, map_mul, coeffIdentity_9 hn, h1, h0]
      rfl

end Arithmetic.FixedDegree
