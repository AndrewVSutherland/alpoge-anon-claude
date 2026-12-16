module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem aEqC {K : Type} [CommRing K] {N : FiniteMassSubmoduleSystem.{0} K} {ρ : Type} [Fintype ρ] {A C : N.Sub ρ}
    (h : A ≤ C) (hl : FiniteMassSubmoduleSystem.rank A = FiniteMassSubmoduleSystem.rank C) : A = C := by
  rcases h.lt_or_eq with hlt | heq
  · exact absurd hl (FiniteMassSubmoduleSystem.strictMono_rank hlt).ne
  · exact heq

theorem redEqTop_4 : Z.red (⊤ : M.Sub κ) = ⊤ := by
  apply aEqC le_top
  rw [Z.finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, B.matrixIdentity_7, Z.hOneIdentity_5]

theorem redEqBot_2 : Z.red (⊥ : M.Sub κ) = ⊥ := by
  symm
  apply aEqC bot_le
  rw [Z.finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot]

theorem redBound (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.comap (toF t)) ≤ (Z.red S).comap (t.map ι) := by
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff]
  exact (Z.polynomialIdentityBound t _).trans (Z.red.monotone (SubmoduleSystem.Sub.comapSubmoduleIff.2 le_rfl))

theorem redEqSupportMonomial {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (BinaryForms.piSubspace U) = BinaryForms.piSubspace fun j => Z.red (U j) := by
  classical
  have hle : Z.red (BinaryForms.piSubspace U) ≤ BinaryForms.piSubspace fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let e : Matrix Unit J O := fun _ i => if i = j then 1 else 0
    have hF : (fun (_ : Unit) (i : J) => if i = j then (1 : 𝔽) else 0) = toF e := by
      funext a i
      show (if i = j then (1 : 𝔽) else 0) = algebraMap O 𝔽 (if i = j then 1 else 0)
      split_ifs <;> simp
    have hK : (fun (_ : Unit) (i : J) => if i = j then (1 : AlgebraicClosureZMod P) else 0) = e.map ι := by
      funext a i
      show (if i = j then (1 : AlgebraicClosureZMod P) else 0) = ι (if i = j then 1 else 0)
      split_ifs <;> simp
    have h1 : BinaryForms.piSubspace U ≤ (U j).comap (toF e) := by
      rw [← hF]
      exact iInf_le (fun j' => (U j').comap fun (_ : Unit) (i : J) => if i = j' then (1 : 𝔽) else 0) j
    rw [hK]
    exact (Z.red.monotone h1).trans (redBound Z e (U j))
  apply aEqC hle
  rw [Z.finrankBoundPolynomialIdentity, BinaryForms.sumIdentity_7, BinaryForms.sumIdentity_7]
  exact Finset.sum_congr rfl fun j _ => (Z.finrankBoundPolynomialIdentity (U j)).symm

end ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData
