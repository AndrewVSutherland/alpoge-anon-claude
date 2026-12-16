import P.ArithmeticMiyaokaYau.FunctionDegrees.ArithmeticEffectiveFormCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace GraphParTheory
open MvPolynomial FunctionFieldCurves
open scoped Classical

theorem powEqToNat_3 {K : Type} [Field K] (a : K) (n : ℤ) : a ^ n = a ^ n.toNat * (a ^ (-n).toNat)⁻¹ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp
  · simp [zpow_neg]

section
variable (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hK : EtaleCoordinatesSubmonoidEndLamPar)
variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}

theorem lamBound_35 (hdInProof : MvPolynomialAdjoinCondition_4) (hC : submonoidEnd Γ C) : ∃ g : Γ.P → ℕ, lamInProof g ∧ ∀ π x, genusImpl ℂ (C π x).K ≤ g π := by
  obtain ⟨n, matrixInProof_26, hn⟩ := hC.1
  refine ⟨fun π => n π ^ 2, matrixInProof_26.pow (lamInProof.const 2), fun π x => ?_⟩
  obtain ⟨G, hG, hd, hz⟩ := hn π x
  exact (hdInProof ℂ (C π x).K (C π x).z G (n π) (C π x).top hG hd hz).2.1

include hT hK

theorem zeroGt_2 (hC : submonoidEnd Γ C) : LamToNatCondition Γ C fun _ _ => 0 :=
  LamToNatCondition.congr (hK.const hC hT.zero) fun _ _ => (map_zero _).symm

theorem hCompInProof (hC : submonoidEnd Γ C) : LamToNatCondition Γ C fun _ _ => 1 :=
  LamToNatCondition.congr (hK.const hC hT.one) fun _ _ => (map_one _).symm

theorem constNatGt (hC : submonoidEnd Γ C) {n : Γ.P → ℕ} (matrixInProof_26 : lamInProof n) : LamToNatCondition Γ C fun π _ => (n π : (C π _).K) :=
  LamToNatCondition.congr (hK.const hC (hT.nat matrixInProof_26)) fun _ _ => (map_natCast _ _).symm

theorem subGt_23 (hC : submonoidEnd Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) (hψ : LamToNatCondition Γ C ψ) :
    LamToNatCondition Γ C fun π x => φ π x - ψ π x :=
  LamToNatCondition.congr (hK.add hC hφ (hK.mul hC (hK.const hC (hT.neg hT.one)) hψ)) fun _ _ => by simp [sub_eq_add_neg]

theorem divEqMulInvGt (hC : submonoidEnd Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) (hψ : LamToNatCondition Γ C ψ) :
    LamToNatCondition Γ C fun π x => φ π x / ψ π x :=
  LamToNatCondition.congr (hK.mul hC hφ (hK.inv hC hψ)) fun _ _ => div_eq_mul_inv _ _

theorem constSmulDefGt (hC : submonoidEnd Γ C) {a : ∀ π, Γ.X π → ℂ} {φ : ∀ π x, (C π x).K} (ha : SubmoduleAckBoundCondition Γ a) (hφ : LamToNatCondition Γ C φ) :
    LamToNatCondition Γ C fun π x => a π x • φ π x :=
  LamToNatCondition.congr (hK.mul hC (hK.const hC ha) hφ) fun _ _ => Algebra.smul_def _ _

omit hT in
theorem submoduleGt_38 {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : submonoidEnd Γ C) (mapMulMulNeZeroEq : lamInProof e)
    (hb : ∀ π x f, R π x f → ∃ f', toNatInProof ℂ f' ≤ e π ∧ R π x f') (hR : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) f,
      LamToNatCondition Γ' (ρ.expMemC C) f → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : submoduleInProof_43 Γ fun π x => ∃ f, R π x f :=
  submoduleInProof_43.congr (hK.ex (W := fun _ => Unit) (R := fun π x f => R π x (f ())) e hC mapMulMulNeZeroEq
    (fun π x f h => let ⟨f', h1, h2⟩ := hb π x _ h; ⟨fun _ => f', fun _ => h1, h2⟩)
    fun Γ' ρ f hf => hR Γ' ρ (fun π x => f π x ()) (ComapDistinctCondition_2.denumerableIdentity hf (Hom.reflImpl Γ') fun _ => ()))
    fun _ _ => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

omit hT in
include hD in
theorem submoduleGt_68 {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : submonoidEnd Γ C) (mapMulMulNeZeroEq : lamInProof e)
    (hb : ∀ π x, (∀ f, toNatInProof ℂ f ≤ e π → R π x f) → ∀ f, R π x f) (hR : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) f,
      LamToNatCondition Γ' (ρ.expMemC C) f → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : submoduleInProof_43 Γ fun π x => ∀ f, R π x f :=
  submoduleInProof_43.congr (hD.not (submoduleGt_38 hK (R := fun π x f => ¬R π x f) e hC mapMulMulNeZeroEq
    (fun π x f h => by_contra fun hn => h (hb π x (fun f' hf' => by_contra fun h' => hn ⟨f', hf', h'⟩) f))
    fun Γ' ρ f hf => hD.not (hR Γ' ρ f hf))) fun _ _ => not_exists_not.symm

end
end GraphParTheory
end Arithmetic.EffectiveFormImpl

