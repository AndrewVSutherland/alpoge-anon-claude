import P.ArithmeticMiyaokaYau.FunctionDegrees.PullNot
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace IdVarTheory
open MvPolynomial FunctionFieldCurves
open scoped Classical

abbrev recInl (Γ : EtaleCoordinates) : EtaleCoordinates := Γ.contDiffAtEqFderiv_2.ackBound fun _ => B

def recInl_4 (Γ : EtaleCoordinates) : Hom (recInl Γ) Γ := (Hom.ackBound_11 Γ.contDiffAtEqFderiv_2 _).trans (Hom.ofNatGt Γ)

abbrev etaleCoordinates_8 (Γ : EtaleCoordinates) : EtaleCoordinates := (recInl Γ).ackBound fun _ => Bool × B

def etaleCoordinates_5 (Γ : EtaleCoordinates) : Hom (etaleCoordinates_8 Γ) Γ := (Hom.ackBound_11 (recInl Γ) _).trans (recInl_4 Γ)

theorem mvPolynomialIdentity_585 (y : ℕ × ℕ → ℂ) : mNePolynomial 0 y = MvPolynomial.C (y (0, 0)) := by simp [mNePolynomial]

theorem addIff_25 {K : Type} [Field K] {a b c d t : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = t ↔ (a * d + c * b) / (b * d) = t := by
  rw [div_add_div _ _ hb hd, mul_comm b c]

theorem aevalIdentity_310 (hR : InlCondition) (hP : MvPolynomialDegreeOfCoeffParData) {C0 : FieldAlgTopParData} {n : ℕ} (hn : C0.TotalDegreeTopCondition n) {f g : C0.K} {D : ℕ}
    (hf : toNatInProof ℂ f + (n + 1) ^ 2 ≤ D) (hg : toNatInProof ℂ g + (n + 1) ^ 2 ≤ D) :
    ∃ v : Bool × B → ℂ, f = C0.analyticAtIdentity D (fun w => v (true, w)) ∧ g = C0.analyticAtIdentity D (fun w => v (false, w)) ∧
      aeval C0.z (mNePolynomial D fun m => v (true, false, m)) ≠ 0 ∧ aeval C0.z (mNePolynomial D fun m => v (false, false, m)) ≠ 0 := by
  obtain ⟨v1, e1, z1Impl⟩ := fEqAeval hR hP _ _ hn _ _ hf
  obtain ⟨v2, e2, z2Impl⟩ := fEqAeval hR hP _ _ hn _ _ hg
  exact ⟨fun q => cond q.1 (v1 q.2) (v2 q.2), e1, e2, z1Impl, z2Impl⟩

def argInProof (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

theorem finCasesSumProductGt (C0 : FieldAlgTopParData) (i : Fin 2) :
    C0.analyticAtIdentity 1 (fun q => if q = (true, argInProof i) ∨ q = (false, 0, 0) then 1 else 0) = C0.z i := by
  fin_cases i <;> simp [FieldAlgTopParData.analyticAtIdentity, mNePolynomial, Finset.sum_product, Finset.sum_range_succ, argInProof]

section
variable (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (hP : MvPolynomialDegreeOfCoeffParData) (hR : InlCondition)
variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}
include hD hT hP hR

theorem matrixLamGt (hC : submonoidEnd Γ C) {D : Γ.P → ℕ} (explicitBounds_8 : lamInProof D) {y : ∀ π, Γ.X π → B → ℂ} (hy : ComapDistinctCondition Γ (fun _ => B) y) :
    LamToNatCondition Γ C fun π x => (C π x).analyticAtIdentity (D π) (y π x) := by
  obtain ⟨n, matrixInProof_26, hn⟩ := hC.1
  exact ⟨⟨fun π => 4 * D π * n π, ((lamInProof.const 4).mul explicitBounds_8).mul matrixInProof_26, fun π x => (hR _ _ (hn π x)).1 _ _⟩,
    submoduleIdentity_95 hD hT hP (hC.pull (recInl_4 Γ)) (explicitBounds_8.comp (recInl_4 Γ).powDvdIdeal) (lamInProof.snd lamInProof.id') (ComapDistinctCondition.pull hy (recInl_4 Γ))
      (hD.var _)⟩

theorem normLeEval (hC : submonoidEnd Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) (hψ : LamToNatCondition Γ C ψ) :
    ∃ D : Γ.P → ℕ, lamInProof D ∧ (∀ π x, toNatInProof ℂ (φ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π) ∧
      ∀ π x, toNatInProof ℂ (ψ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π := by
  obtain ⟨matrixInProof_26, -⟩ := hC.1.choose_spec
  obtain ⟨e, mapMulMulNeZeroEq, he⟩ := hφ.1
  obtain ⟨e', hHe_4, heImpl⟩ := hψ.1
  exact ⟨_, (mapMulMulNeZeroEq.add hHe_4).add ((matrixInProof_26.add (lamInProof.const 1)).pow (lamInProof.const 2)),
    fun π x => Nat.add_le_add_right (Nat.le_add_right_of_le (he π x)) _,
    fun π x => Nat.add_le_add_right ((heImpl π x).trans (Nat.le_add_left _ _)) _⟩

theorem submoduleIdentity_168 (hC : submonoidEnd Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) (hψ : LamToNatCondition Γ C ψ) :
    submoduleInProof_43 Γ fun π x => φ π x = ψ π x := by
  obtain ⟨D, explicitBounds_8, hfDImpl, -⟩ := normLeEval hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  have lamInProof_110 := explicitBounds_8.comp (Hom.ackBound_11 Γ fun _ => B).powDvdIdeal
  refine submoduleInProof_43.congr (submoduleGt_35 hD (R := fun π x v => φ π x = (C π x).analyticAtIdentity (D π) v ∧ ψ π x = (C π x).analyticAtIdentity (D π) v)
    (hD.and (submoduleIdentity_101 hD (hφ.pull (Hom.ackBound_11 Γ _)) lamInProof_110 (hD.var _))
      (submoduleIdentity_101 hD (hψ.pull (Hom.ackBound_11 Γ _)) lamInProof_110 (hD.var _)))) fun π x => ⟨fun h => ?_, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  obtain ⟨v, hvImpl⟩ := (hR _ _ (hn π x)).2 _ _ (hfDImpl π x)
  exact ⟨v, hvImpl, h ▸ hvImpl⟩

theorem algebraMapGt_17 (hC : submonoidEnd Γ C) {a : ∀ π, Γ.X π → ℂ} (ha : SubmoduleAckBoundCondition Γ a) :
    LamToNatCondition Γ C fun π x => algebraMap ℂ _ (a π x) := by
  have hy : ComapDistinctCondition Γ (fun _ => B) fun π x q => if q = (true, 0, 0) then a π x else if q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.comapDistinct fun _ => B) fun p => p.2 = (true, 0, 0)) (SubmoduleAckBoundCondition.pull ha (Hom.comapDistinct_2 Γ _))
      (hT.ite (hD.pure (Γ := Γ.comapDistinct fun _ => B) fun p => p.2 = (false, 0, 0)) hT.one hT.zero)
  exact LamToNatCondition.congr (matrixLamGt hD hT hP hR hC (lamInProof.const 0) hy) fun π x => by simp [FieldAlgTopParData.analyticAtIdentity, mvPolynomialIdentity_585]

theorem pureComapDistinctGt (hC : submonoidEnd Γ C) (j : Γ.P → Fin 2) : LamToNatCondition Γ C fun π x => (C π x).z (j π) := by
  have hy : ComapDistinctCondition Γ (fun _ => B) fun π _ q => if q = (true, argInProof (j π)) ∨ q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.comapDistinct fun _ => B) fun p => p.2 = (true, argInProof (j p.1)) ∨ p.2 = (false, 0, 0)) hT.one hT.zero
  exact LamToNatCondition.congr (matrixLamGt hD hT hP hR hC (lamInProof.const 1) hy) fun π x => (finCasesSumProductGt (C π x) (j π)).symm

end
end IdVarTheory
end Arithmetic.EffectiveFormImpl

