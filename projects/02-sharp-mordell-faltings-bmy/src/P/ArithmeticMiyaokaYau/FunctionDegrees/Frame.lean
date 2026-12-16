import P.ArithmeticMiyaokaYau.FunctionDegrees.AevalGt
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace GraphParTheory
open MvPolynomial FunctionFieldCurves
open scoped Classical

def comapDistinct_3 (Γ : EtaleCoordinates) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.comapDistinct W) (Γ.comapDistinct W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, lamInProof.lamInProof_14 lamInProof.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem pullComapDistinctGt {Γ : EtaleCoordinates} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : ComapDistinctCondition Γ W' a)
    (f : ∀ π, W π → W' π) : ComapDistinctCondition Γ W fun π x w => a π x (f π w) := SubmoduleAckBoundCondition.pull h (comapDistinct_3 Γ f)

def frameInProof_18 (extInProof_5 : CardInjectiveSupportMonomialPrimes) {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K] (f : K)
    (h : ∀ c : ℂ, f ≠ algebraMap ℂ K c) : Frame ℂ K :=
  ⟨f, (extInProof_5.frameCondition ℂ K f h).choose, (extInProof_5.frameCondition ℂ K f h).choose_spec⟩

theorem algebraMapDistinct_25 {K : Type} [Field K] [Algebra ℂ K] (X : Frame ℂ K) : ∀ c : ℂ, X.x ≠ algebraMap ℂ K c :=
  fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this

section
variable (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hK : EtaleCoordinatesSubmonoidEndLamPar) (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2)
variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}
include hD hT hK hNatDegreeLeN

theorem sumGt_72 (hC : submonoidEnd Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (hJImpl : FormsNcardCondition J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : ComapDistinctCondition_2 Γ C J φ) {a : ∀ π, Γ.X π → J π → ℂ} (ha : ComapDistinctCondition Γ J a) :
    LamToNatCondition Γ C fun π x => ∑ j, a π x j • φ π x j :=
  sumGt_16 hD hT hK hNatDegreeLeN hC hJImpl (φ := fun π x j => a π x j • φ π x j)
    (ComapDistinctCondition_2.intro fun _ ρ j => constSmulDefGt hT hK (hC.pull ρ) (ComapDistinctCondition.denumerableIdentity ha ρ j) (ComapDistinctCondition_2.denumerableIdentity hφ ρ j))

theorem submoduleGtLinearIndependent_2 (hC : submonoidEnd Γ C) {J : Γ.P → Type} (hJImpl : FormsNcardCondition J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : ComapDistinctCondition_2 Γ C J φ) : submoduleInProof_43 Γ fun π x => LinearIndependent ℂ (φ π x) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := hJImpl.1 π; Fintype.ofFinite _
  refine submoduleInProof_43.congr (hD.encodeInProof_3 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = 0 → ∀ j, c j = 0)
    fun Γ' ρ a ha => hD.imp (hK.eq (hC.pull ρ) (sumGt_72 hD hT hK hNatDegreeLeN (hC.pull ρ) (hJImpl.comp ρ.powDvdIdeal) (ComapDistinctCondition_2.pull hφ ρ) ha)
      (zeroGt_2 hT hK (hC.pull ρ))) (hD.encodeInProof (hJImpl.comp ρ.powDvdIdeal) fun _ ρ' j =>
        submoduleInProof_43.congr (hT.eq (ComapDistinctCondition.denumerableIdentity ha ρ' j) hT.zero) fun _ _ => Iff.rfl)) fun π x => Fintype.linearIndependent_iff

theorem submoduleGt_59 (hC : submonoidEnd Γ C) {J : Γ.P → Type} (hJImpl : FormsNcardCondition J) {φ : ∀ π x, J π → (C π x).K} {ψ : ∀ π x, (C π x).K}
    (hφ : ComapDistinctCondition_2 Γ C J φ) (hψ : LamToNatCondition Γ C ψ) : submoduleInProof_43 Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x)) := by
  haveI : ∀ π, Fintype (J π) := fun π => have := hJImpl.1 π; Fintype.ofFinite _
  refine submoduleInProof_43.congr (hD.encodeInProof_4 (W := J) (R := fun π x c => ∑ j, c j • φ π x j = ψ π x)
    fun Γ' ρ a ha => hK.eq (hC.pull ρ) (sumGt_72 hD hT hK hNatDegreeLeN (hC.pull ρ) (hJImpl.comp ρ.powDvdIdeal) (ComapDistinctCondition_2.pull hφ ρ) ha)
      (hψ.pull ρ)) fun π x => by rw [Submodule.mem_span_range_iff_exists_fun]

theorem addGt_125 (Γ : EtaleCoordinates) {D : Γ.P → ℕ} (explicitBounds_8 : lamInProof D) {a : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (ha : ComapDistinctCondition Γ (fun _ => ℕ × ℕ) a) (i : Fin 2) : ComapDistinctCondition Γ (fun _ => ℕ × ℕ) fun π x m =>
      if (if i = 0 then m.1 else m.2) < D π then ((if i = 0 then m.1 else m.2) + 1) *
        a π x (if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1)) else 0 := by
  have matrixGt_3 : lamInProof fun p : (Σ _ : Γ.P, ℕ × ℕ) => if (if i = 0 then p.2.1 else p.2.2) < D p.1 then
      (if i = 0 then p.2.1 else p.2.2) + 1 else 0 :=
    (explicitBounds_8.comp (lamInProof.matrixGt_2 lamInProof.id')).lamInProof_2 fun p => by split_ifs <;> omega
  refine SubmoduleAckBoundCondition.congr (hT.ite (hD.pure (Γ := Γ.comapDistinct fun _ => ℕ × ℕ) fun p => (if i = 0 then p.2.1 else p.2.2) < D p.1)
    (hT.mul (hT.nat matrixGt_3) (pullComapDistinctGt ha fun _ m => if i = 0 then (m.1 + 1, m.2) else (m.1, m.2 + 1))) hT.zero)
    fun p x => ?_
  by_cases h : (if i = 0 then p.2.1 else p.2.2) < D p.1 <;> simp [h]

omit hNatDegreeLeN in
include hNatDegreeLeN in
theorem lamBoundGraphGt (hcomapEq : ArithmeticEffectiveFormCondition_4) (hdInProof : MvPolynomialAdjoinCondition_4) (arithmeticAllDegreesForm : CoprimeCoeffConditionCondition) (hC : submonoidEnd Γ C) {φ : ∀ π x, (C π x).K}
    {X : ∀ π x, Frame ℂ (C π x).K} (hX : LamToNatCondition Γ C fun π x => (X π x).x) (hφ : LamToNatCondition Γ C φ) :
    LamToNatCondition Γ C fun π x => (X π x).D (φ π x) := by
  obtain ⟨g, tg, hg⟩ := lamBound_35 hdInProof hC
  obtain ⟨euImpl, hPull_14, heuImpl⟩ := hX.1
  obtain ⟨ev, hPull_19, logHeightLeFinrank⟩ := hφ.1
  refine hK.graph hC (e := fun π => 2 * ev π + 2 * g π + 2 * euImpl π)
    ((((lamInProof.const 2).mul hPull_19).add ((lamInProof.const 2).mul tg)).add ((lamInProof.const 2).mul hPull_14))
    (fun π x => ((hcomapEq ℂ _).aevalEqPolynomial _ _).trans (by
      have := hg π x; have : toNatInProof ℂ (X π x).x ≤ euImpl π := heuImpl π x; have := logHeightLeFinrank π x; omega))
    fun Γ' ρ ψ hψ => ?_
  have explicitBounds_8 : lamInProof fun π => euImpl (ρ.par π) + ev (ρ.par π) + 1 := ((hPull_14.add hPull_19).add (lamInProof.const 1)).comp ρ.powDvdIdeal
  refine submoduleInProof_43.congr (hD.encodeInProof_3 (W := fun _ => ℕ × ℕ) (R := fun π x y =>
    aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (mNePolynomial (euImpl (ρ.par π) + ev (ρ.par π) + 1) y) = 0 →
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (mNePolynomial (euImpl (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.1 < euImpl (ρ.par π) + ev (ρ.par π) + 1 then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
      aeval ![(X (ρ.par π) (ρ.pt x)).x, φ (ρ.par π) (ρ.pt x)] (mNePolynomial (euImpl (ρ.par π) + ev (ρ.par π) + 1) fun m =>
        if m.2 < euImpl (ρ.par π) + ev (ρ.par π) + 1 then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ π x = 0)
    fun Γ'' ρ' a ha => ?_) fun π x => (arithmeticAllDegreesForm _ _ _ _ (by have : toNatInProof ℂ (X (ρ.par π) (ρ.pt x)).x ≤ euImpl (ρ.par π) := heuImpl _ _; omega)
      (by have := logHeightLeFinrank (ρ.par π) (ρ.pt x); omega)).2 _ _ rfl
  have submoduleMatrix_8 := hC.pull (ρ'.trans ρ)
  have hExplicitBoundsIdentity := explicitBounds_8.comp ρ'.powDvdIdeal
  have P0 := aevalGt_4 hD hT hK hNatDegreeLeN submoduleMatrix_8 hExplicitBoundsIdentity (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) ha
  have colIdentityMemValuationSubring := aevalGt_4 hD hT hK hNatDegreeLeN submoduleMatrix_8 hExplicitBoundsIdentity (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (addGt_125 hD hT hK hNatDegreeLeN Γ'' hExplicitBoundsIdentity ha 0)
  have BinaryPolynomialImpl := aevalGt_4 hD hT hK hNatDegreeLeN submoduleMatrix_8 hExplicitBoundsIdentity (hX.pull (ρ'.trans ρ)) (hφ.pull (ρ'.trans ρ)) (addGt_125 hD hT hK hNatDegreeLeN Γ'' hExplicitBoundsIdentity ha 1)
  exact submoduleInProof_43.congr (hD.imp (hK.eq submoduleMatrix_8 P0 (zeroGt_2 hT hK submoduleMatrix_8))
    (hK.eq submoduleMatrix_8 (hK.add submoduleMatrix_8 colIdentityMemValuationSubring (hK.mul submoduleMatrix_8 BinaryPolynomialImpl (hψ.pull ρ'))) (zeroGt_2 hT hK submoduleMatrix_8))) fun _ _ => by simp <;> exact Iff.rfl

omit hT hNatDegreeLeN in
theorem submoduleGt_65 (extInProof_5 : CardInjectiveSupportMonomialPrimes) (hcomapEq : ArithmeticEffectiveFormCondition_4) {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ)
    (hC : submonoidEnd Γ C) (mapMulMulNeZeroEq : lamInProof e) (hb : ∀ π x X, R π x X → ∃ X', toNatInProof ℂ X'.x ≤ e π ∧ R π x X')
    (hR : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (X : ∀ π x, Frame ℂ (ρ.expMemC C π x).K), (LamToNatCondition Γ' (ρ.expMemC C) fun π x => (X π x).x) →
      submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) : submoduleInProof_43 Γ fun π x => ∃ X, R π x X := by
  have ext : ∀ π x (X : Frame ℂ (C π x).K) h, frameInProof_18 extInProof_5 X.x h = X := fun π x X _ => (hcomapEq ℂ _).ext _ _ rfl
  refine submoduleInProof_43.congr (submoduleGt_38 hK (R := fun π x f => ∃ h : ∀ c : ℂ, f ≠ algebraMap ℂ _ c, R π x (frameInProof_18 extInProof_5 f h)) e hC mapMulMulNeZeroEq
    (fun π x f ⟨h, hr⟩ => let ⟨X', h1, h2⟩ := hb π x _ hr; ⟨X'.x, h1, algebraMapDistinct_25 X', by rw [ext]; exact h2⟩)
    fun Γ' ρ f hf => hD.given (R := fun π x => ∀ c : ℂ, f π x ≠ algebraMap ℂ _ c)
      (S := fun π x h => R (ρ.par π) (ρ.pt x) (frameInProof_18 extInProof_5 (f π x) h))
      (hD.complexInProof fun Γ'' ρ' a ha => hD.not (hK.eq (hC.pull (ρ'.trans ρ)) (hf.pull ρ') (hK.const (hC.pull (ρ'.trans ρ)) ha)))
      fun Γ'' ρ' h => hR Γ'' (ρ'.trans ρ) (fun π x => frameInProof_18 extInProof_5 (f (ρ'.par π) (ρ'.pt x)) (h π x)) (hf.pull ρ'))
    fun π x => ⟨fun ⟨X, hX⟩ => ⟨X.x, algebraMapDistinct_25 X, by rw [ext]; exact hX⟩, fun ⟨_, _, hr⟩ => ⟨_, hr⟩⟩

end
end GraphParTheory
end Arithmetic.EffectiveFormImpl

