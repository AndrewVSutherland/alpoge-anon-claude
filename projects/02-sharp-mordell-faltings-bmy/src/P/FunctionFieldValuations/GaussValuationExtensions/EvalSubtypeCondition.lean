import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.ReflectMulPowInvertibleTheory
open Polynomial

variable {K Ω : Type} [Field K] [Field Ω]

def ArithmeticCondition_585 (G : Subring (K × Ω)) : Prop := ∀ b : Ω, ((0 : K), b) ∈ G → b = 0

theorem valuationDistinct_3 (Γ : Subring (K × Ω)) (hΓ : ArithmeticCondition_585 Γ) :
    ∃ M, Γ ≤ M ∧ ArithmeticCondition_585 M ∧ ∀ G, M ≤ G → ArithmeticCondition_585 G → G = M := by
  obtain ⟨M, hZornLeNonemptySubring, hM⟩ := zorn_le_nonempty₀ {G : Subring (K × Ω) | ArithmeticCondition_585 G}
    (fun c hc ch y hy => ⟨sSup c, fun b hb => by
      obtain ⟨G, hG, h⟩ := (Subring.mem_sSup_of_directedOn ⟨y, hy⟩ ch.directedOn).1 hb
      exact hc hG b h, fun G hG => le_sSup hG⟩) Γ hΓ
  exact ⟨M, hZornLeNonemptySubring, hM.prop, fun G h hG => (hM.eq_of_le hG h).symm⟩

def degreeOfEqMinpoly (M : Subring (K × Ω)) : M →+* K := (RingHom.fst K Ω).comp M.subtype

theorem injectiveGt_5 {M : Subring (K × Ω)} (hM : ArithmeticCondition_585 M) : Function.Injective (degreeOfEqMinpoly M) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : a.1.1 = 0 := ha
  have m : ((0 : K), a.1.2) ∈ M := by
    have := a.2
    rwa [show a.1 = (0, a.1.2) from Prod.ext h1 rfl] at this
  exact Subtype.ext (Prod.ext h1 (hM _ m))

def mvPolynomialEqAdjoin (M : Subring (K × Ω)) : Subring K := (degreeOfEqMinpoly M).range

def comapAlgebraMap_2 {M : Subring (K × Ω)} (hM : ArithmeticCondition_585 M) : M ≃+* mvPolynomialEqAdjoin M :=
  RingEquiv.ofBijective (degreeOfEqMinpoly M).rangeRestrict ⟨fun _ _ h => injectiveGt_5 hM (congrArg Subtype.val h),
    (degreeOfEqMinpoly M).rangeRestrict_surjective⟩

def instMulIdentityCard {M : Subring (K × Ω)} (hM : ArithmeticCondition_585 M) : mvPolynomialEqAdjoin M →+* Ω :=
  ((RingHom.snd K Ω).comp M.subtype).comp (comapAlgebraMap_2 hM).symm.toRingHom

theorem arithmeticMem {M : Subring (K × Ω)} {m : K × Ω} (hm : m ∈ M) : m.1 ∈ mvPolynomialEqAdjoin M := ⟨⟨m, hm⟩, rfl⟩

theorem analyticAtIdentity_2 {M : Subring (K × Ω)} (hM : ArithmeticCondition_585 M) {m : K × Ω} (hm : m ∈ M) :
    instMulIdentityCard hM ⟨m.1, arithmeticMem hm⟩ = m.2 := by
  have : (⟨m.1, arithmeticMem hm⟩ : mvPolynomialEqAdjoin M) = comapAlgebraMap_2 hM ⟨m, hm⟩ := rfl
  simp only [instMulIdentityCard, this, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply]
  rfl

def EvalSubtypeCondition (B : Subring K) (g : B →+* Ω) : Prop :=
  ∀ (y : K) (ω : Ω), (∀ p : B[X], eval₂ B.subtype y p = 0 → eval₂ g ω p = 0) → y ∈ B

theorem ringHomProd {M : Subring (K × Ω)} (hM : ArithmeticCondition_585 M) (hmax : ∀ G, M ≤ G → ArithmeticCondition_585 G → G = M) :
    EvalSubtypeCondition (mvPolynomialEqAdjoin M) (instMulIdentityCard hM) := fun y ω h => by
  let Φ : (mvPolynomialEqAdjoin M)[X] →+* K × Ω := RingHom.prod (eval₂RingHom (mvPolynomialEqAdjoin M).subtype y) (eval₂RingHom (instMulIdentityCard hM) ω)
  have hle : M ≤ Φ.range := fun m hm => ⟨C ⟨m.1, arithmeticMem hm⟩, by
    simp only [Φ, RingHom.prod_apply, coe_eval₂RingHom, eval₂_C, analyticAtIdentity_2 hM hm]; rfl⟩
  have hf : ArithmeticCondition_585 Φ.range := by
    rintro b ⟨p, hp⟩
    have h1 : eval₂ (mvPolynomialEqAdjoin M).subtype y p = 0 := congrArg Prod.fst hp
    have h2 : eval₂ (instMulIdentityCard hM) ω p = b := congrArg Prod.snd hp
    rw [← h2]
    exact h p h1
  have e := hmax _ hle hf
  have hX : (y, ω) ∈ M := e ▸ ⟨X, by simp [Φ]⟩
  exact arithmeticMem hX

end Arithmetic.FunctionFieldValuations.ReflectMulPowInvertibleTheory
