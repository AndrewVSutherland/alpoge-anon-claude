module
public import P.GaloisPrimeEstimates.DigitExpansions.CoeMinCoeSubDef
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.TowerConstants.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.PrimeFamilies.Split
public import P.GaloisPrimeEstimates.PrimeFamilies.FamilyConditionDrop
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section Reindex
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.reindexImpl {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q' : σ' → ℕ} [∀ β, NeZero (q' β)]
    (eqv : σ ≃ σ') {B e : ℝ} (h : w.SrcCompatAevalIffTgtData ω S n a (fun α => q' (eqv α)) B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P => a P ∘ eqv.symm) q' B e := by
  intro X hX
  have hX' : IsUniformLocal fun o α => X (eqv α) o := by
    have := ExportDependsOnTheory.submoduleIndep hX (Equiv.piCongrLeft (fun β => ZMod (q' β)) eqv).symm
    convert this using 2
    funext α
    simp
  have h1 := (h (fun α => X (eqv α)) hX').reindexImpl hst eqv
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → lieLeNorm (X β₁) = lieLeNorm (X β₂) := by
    rintro _ _ rfl
    rfl
  have h2 : ((fun α => lieLeNorm (X (eqv α))) ∘ eqv.symm) = fun β => lieLeNorm (X β) := by
    funext β
    exact key _ _ (eqv.apply_symm_apply β)
  rw [h2] at h1
  exact h1

theorem qGt_2 {ω : TotalDegreeRegularCondition} {S : ℝ} {n Q : ℕ} (h : MatrixPosCardBitsData ω S n fun _ : Unit => Q) (ι : Type) :
    MatrixPosCardBitsData ω S n fun _ : ι => Q := fun _ => h ()

theorem qGt {ω : TotalDegreeRegularCondition} {S : ℝ} {n q₀ q₁ Q : ℕ} (h₀ : MatrixPosCardBitsData ω S n fun _ : Unit => q₀)
    (h₁ : MatrixPosCardBitsData ω S n fun _ : Unit => q₁) (hq₀ : 0 < q₀) (hlo : q₀ ≤ Q) (hhi : Q ≤ q₁) :
    MatrixPosCardBitsData ω S n fun _ : Unit => Q := by
  intro _
  refine ⟨(Real.log_le_log (by exact_mod_cast hq₀.trans_le hlo) (by exact_mod_cast hhi)).trans (h₁ ()).1,
    fun P hP => ((h₀ ()).2 P hP).trans (by exact_mod_cast hlo)⟩

omit [Fintype σ] [DecidableEq σ] in
theorem elimInProof_32 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ} (h : MatrixPosCardBitsData ω S n q)
    (h' : MatrixPosCardBitsData ω S n q') : MatrixPosCardBitsData ω S n (Sum.elim q q') := by
  rintro (x | x)
  exacts [h x, h' x]

end Reindex

def equivOfBijective_3 (r : ℕ) : Fin (2 ^ r) ⊕ Fin (2 ^ r) ≃ Fin (2 ^ (r + 1)) :=
  Equiv.ofBijective
    (Sum.elim (fun β => ⟨2 * β, by have := β.2; rw [pow_succ]; omega⟩)
      (fun β => ⟨2 * β + 1, by have := β.2; rw [pow_succ]; omega⟩))
    (by
      constructor
      · rintro (x | x) (y | y) hxy <;> simp [Fin.ext_iff] at hxy
        · exact congrArg Sum.inl (Fin.ext hxy)
        · omega
        · omega
        · exact congrArg Sum.inr (Fin.ext hxy)
      · intro k
        have hk : (k : ℕ) < 2 ^ r * 2 := lt_of_lt_of_eq k.2 (pow_succ 2 r)
        rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
        · exact ⟨Sum.inl ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩
        · exact ⟨Sum.inr ⟨j, by omega⟩, Fin.ext (by simp [hj])⟩)

theorem inlEqMul (r : ℕ) (β : Fin (2 ^ r)) : ((equivOfBijective_3 r (Sum.inl β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β :=
  rfl

theorem inrEqAdd (r : ℕ) (β : Fin (2 ^ r)) :
    ((equivOfBijective_3 r (Sum.inr β) : Fin (2 ^ (r + 1))) : ℕ) = 2 * β + 1 :=
  rfl

end ZeroFreeHalfPlane
