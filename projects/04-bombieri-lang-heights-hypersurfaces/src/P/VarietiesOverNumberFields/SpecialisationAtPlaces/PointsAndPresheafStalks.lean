module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Variety

namespace LiftCondition_184
variable {k : Type} [Field k] {V : Variety k} {F : Type} [Field F] [Algebra k F]

def presheafStalk_4 (x : V.X) : V.X.presheaf.stalk x ≃+* localRingImpl x :=
  RingEquiv.ofBijective (algebraMap (V.X.presheaf.stalk x) V.K).rangeRestrict
    ⟨fun _ _ h => injectiveAlgebraMap_3 x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

def toPointImpl (P : V.Point F) : Arithmetic.V.PointImpl V.K F where
  A := localRingImpl P.pt
  φ := P.eval.comp (presheafStalk_4 P.pt).symm.toRingHom

theorem regAtIff_2 (P : V.Point F) (f : V.K) : f ∈ (toPointImpl P).A ↔ RegAt P.pt f := Iff.rfl

private theorem valueIdentity_58 (P : V.Point F) (y : localRingImpl P.pt) : (toPointImpl P).φ y = P.value y := by
  obtain ⟨_, a, rfl⟩ := y
  rw [Variety.Point.valueEqEval]
  exact congrArg P.eval ((RingEquiv.symm_apply_eq _).2 rfl)

theorem valueIdentity_40 (P : V.Point F) : (toPointImpl P).val = P.value := by
  funext y
  unfold Arithmetic.V.PointImpl.val
  split_ifs with h
  · exact valueIdentity_58 P ⟨y, h⟩
  · show 0 = Function.extend (algebraMap _ V.K) P.eval 0 y
    rw [Function.extend_apply' _ _ _ h]
    rfl

private theorem regAtEqMvPolynomial (P : V.Point F) {σ : Type} {w : σ → V.K} (hw : ∀ j, RegAt P.pt (w j))
    (p : MvPolynomial σ ℤ) : RegAt P.pt (MvPolynomial.aeval w p) ∧
      P.value (MvPolynomial.aeval w p) = MvPolynomial.aeval (P.value ∘ w) p := by
  let w₀ : σ → localRingImpl P.pt := fun j => ⟨w j, hw j⟩
  have key : ∀ {S : Type} [CommRing S] (ψ : localRingImpl P.pt →+* S),
      ψ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (ψ ∘ w₀) p := by
    intro S _ ψ
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
      RingHom.ext_int (ψ.comp _) (algebraMap ℤ S)]
  have h₁ : MvPolynomial.aeval w p = ((MvPolynomial.aeval w₀ p : localRingImpl P.pt) : V.K) :=
    (key (localRingImpl P.pt).subtype).symm
  have h₂ : (toPointImpl P).φ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (P.value ∘ w) p :=
    (key (toPointImpl P).φ).trans (congrArg (fun u => MvPolynomial.aeval u p) (funext fun j => valueIdentity_58 P (w₀ j)))
  rw [h₁]
  exact ⟨(MvPolynomial.aeval w₀ p).2, (valueIdentity_58 P _).symm.trans h₂⟩

theorem exceptionalValue [NumberField k] {G G' : ℕ → ℕ} (hG : Lift G G') (hL : SizeCalculus.ModelCondition G) {q s g : ℕ}
    (𝒜 : V.Atlas q s) (h𝒜 : 𝒜.CardNatAbsCondition g) [NumberField F] (P : V.Point F) (hP : P.pt ∈ (𝒜.U 0).1) {f : V.K}
    (hf : AlgOfSize g 𝒜.τ f) (hreg : ¬ RegAt P.pt f) : Exceptional (G' g) (P.value ∘ 𝒜.τ) := by
  obtain ⟨-, -, -, -, quotInProof_4, -, -, -, valuationCondition_92, -⟩ := hL
  have hlt : ∀ b, b < G b := fun b => calc
    b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.1.2 b
  have hmono : ∀ {σ : Type} {e e' : ℕ} (H : MvPolynomial σ ℤ), e ≤ e' → Bounded e H → Bounded e' H :=
    fun _ he hH => ⟨hH.1.trans he, hH.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  let E : FieldCharZeroCharZeroQuotData := ⟨V.K, Fin V.dim, 𝒜.τ, 𝒜.independent⟩
  have hsg := h𝒜.1
  have hbase : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hdim : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hbase
  have finInfLeD : E.FamImpl g (𝒜.t 0) := ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
    h𝒜.2 0⟩
  have hgen : f ∈ gen (𝒜.t 0) := by rw [𝒜.generates]; trivial
  obtain ⟨a, b, -, hb, hb0Impl, hab⟩ := quotInProof_4 E g (Fin s) (𝒜.t 0) f finInfLeD hf hgen
  have ht : ∀ j, RegAt P.pt (𝒜.t 0 j) := fun j =>
    (𝒜.coordinates 0 (𝒜.t 0 j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hspec : Specialises (𝒜.t 0) (P.value ∘ 𝒜.t 0) := fun p hp => by
    rw [← (regAtEqMvPolynomial P ht p).2, hp, ← map_zero (algebraMap k V.K), Variety.Point.schemeIdentity, map_zero]
  have hvalImpl : MvPolynomial.aeval (P.value ∘ 𝒜.t 0) b = 0 := by
    rw [← (regAtEqMvPolynomial P ht b).2]
    by_contra hNeInProof
    have hunit := (Variety.Point.valueIff P).1 hNeInProof
    rw [(eq_inv_mul_iff_mul_eq₀ hb0Impl).2 hab] at hreg
    exact hreg ((localRingImpl P.pt).mul_mem hunit.2.2 (regAtEqMvPolynomial P ht a).1)
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := valuationCondition_92 E (G g) (Fin s) (𝒜.t 0) 𝒜.base b rfl
    (fun l => let ⟨R, hR0Impl, hRb, hR⟩ := h𝒜.2 0 l; ⟨R, hR0Impl, hmono R (hlt g).le hRb, hR⟩) hb hb0Impl
  have hiterImpl : Monotone fun n => G^[n] g :=
    monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact (hlt _).le
  have liftInProof_38 : G (G g) ≤ G' g := (hiterImpl (by norm_num : 2 ≤ 99)).trans (hG.2 g)
  have hz : MvPolynomial.aeval ((P.value ∘ 𝒜.t 0) ∘ 𝒜.base) H = 0 := hH F _ hspec hvalImpl
  exact ⟨H, hH0, hmono H liftInProof_38 boundedDegree_138, hz⟩

end LiftCondition_184

open LiftCondition_184 in
theorem liftCondition_92 : LiftCondition_184 := by
  intro G G' hG hL k _ _ V q s 𝒜 F _ _ _ P hP
  refine ⟨toPointImpl P, valueIdentity_40 P, fun g h𝒜 => ?_⟩
  by_cases hgen : AlgOfSizeCondition g 𝒜.τ (toPointImpl P)
  · exact Or.inr hgen
  · simp only [AlgOfSizeCondition, not_forall] at hgen
    obtain ⟨f, hf, hfA⟩ := hgen
    exact Or.inl (exceptionalValue hG hL 𝒜 h𝒜 P hP hf hfA)

end Arithmetic.CompleteVarieties
