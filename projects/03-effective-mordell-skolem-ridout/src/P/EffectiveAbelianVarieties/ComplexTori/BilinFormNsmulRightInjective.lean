import P.EffectiveAbelianVarieties.ComplexTori.AlgebraMapIdentity
import P.EffectiveAbelianVarieties.ComplexTori.LawMvPolynomialIsWeightedData
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero

namespace ComplexTori.T

open CategoryTheory AlgebraicGeometry Matrix AlgebraicNumberSetting ThetaCharacteristics.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : snocLast} {e : AlgebraicNumbers →+* ℂ} {B : OverSpecGrpGaloisData M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AllData.Pt B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}
namespace ExtBasisNsmulRightInjectiveTheory

open ThetaCharacteristics.K.SpanBoundArithmeticActionCondition
variable {τ : RingAut ℂ} {a a' a'' b b' : V (Fin g)} {n : ℕ}

theorem addSubgroupIff_2 : a ∈ addSubgroupInProof g ↔ ∃ l, weierstrassPIdentity l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' weierstrassPIdentity fun _ _ => addIdentity_8 _ _).range.closure_eq a :)

noncomputable def powIdentity_2 (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem subtypeMembership (i) : powIdentity_2 g i ∈ addSubgroupInProof g := by
  rcases i with i | i
  · exact addSubgroupIff_2.2 ⟨(Pi.single i 1, 0), by rw [singleIdentity_30]; ext j <;> simp [powIdentity_2]⟩
  · exact addSubgroupIff_2.2 ⟨(0, Pi.single i 1), by rw [singleIdentity_53]; ext j <;> simp [powIdentity_2]⟩

theorem finrankLeMinpoly_2 {G : AddSubgroup (V (Fin g))} (h : ∀ i, powIdentity_2 g i ∈ G) : addSubgroupInProof g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := addSubgroupIff_2.1 ha
  rw [← (powIdentity_2 g).sum_repr (weierstrassPIdentity l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [powIdentity_2, weierstrassPIdentity, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [powIdentity_2, weierstrassPIdentity, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem iffXIdentity (hσ : ∀ z ∈ M, σ (e z) = e z) :
    IntermediateFieldBaseSubmoduleSum j σ a a' ↔ AllData.Pt.map B _ (algebraMapIdentity_24 hσ) (j a) = j a' :=
  ⟨fun k => AllData.Pt.ext k, fun k => congrArg AllData.Pt.xIdentity_2 k⟩

variable (j) in
def Int (A : LinearMap.BilinForm ℝ (V (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n

noncomputable def constantCoeffEqAdd (g : ℕ) : LinearMap.BilinForm ℝ (V (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * sym a b) (fun _ _ _ => by rw [symIdentity_8, mul_add])
    (fun _ _ _ => by rw [symIdentity, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [symIdentity_7, mul_add])
    fun _ _ _ => by rw [symIdentity_3, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (V (Fin g))}

theorem aIdentity_46 {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • powIdentity_2 g i) (m • powIdentity_2 g i') = A' (m • powIdentity_2 g i) (m • powIdentity_2 g i')) : A = A' :=
  LinearMap.ext_basis (powIdentity_2 g) (powIdentity_2 g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end ExtBasisNsmulRightInjectiveTheory

end ComplexTori.T
