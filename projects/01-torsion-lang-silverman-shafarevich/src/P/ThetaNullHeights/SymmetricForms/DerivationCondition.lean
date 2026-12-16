module
public import P.ThetaNullHeights.SymmetricForms.SubalgebraOpens

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.ModelConditionCondition
open MvPolynomial Matrix Arithmetic.MatrixConditionSubmonoidSingleData Complex

private theorem subalgebraEqElim {g M : ℕ} (p : opensInProof g) (c : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) :
    subalgebraInProof_12.valueImpl p (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M c)) =
      t.elim (expInProof M (matrixInProof_68 p.1) c) fun q =>
        p.1 none * (2 * Real.pi * I) * prodCexp {q.1.1, q.1.2} M (matrixInProof_68 p.1) 0 c := by
  rw [expInProof_5, Derivation.leibniz, subalgebraIdentity_5]
  cases t with
  | none =>
    rw [subalgebraEqZero, smul_zero, zero_add, if_pos rfl, smul_eq_mul, mul_one]
    show prodCexp 0 M (matrixInProof_68 p.1) 0 c = expInProof M (matrixInProof_68 p.1) c
    rw [expInProof, tsumCongrMultisetEq]
  | some q =>
    rw [subalgebraEqSubalgebraOpens, if_neg (Option.some_ne_none q), smul_zero, add_zero, smul_eq_mul,
      map_mul, map_smul]
    show p.1 none * ((2 * Real.pi * I) * prodCexp (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixInProof_68 p.1) 0 c) =
      p.1 none * (2 * Real.pi * I) * prodCexp (q.1.1 ::ₘ q.1.2 ::ₘ 0) M (matrixInProof_68 p.1) 0 c
    ring

private theorem detEqUpdateRow_2 {g : ℕ} (N : Matrix (Fin g) (Fin g) ℂ) (w w' : Fin g → ℂ) (j k : Fin g) :
    N.det * (w j * w' k + w k * w' j) = ∑ i, (N.updateRow i w).det * (N i j * w' k + N i k * w' j) := by
  have h₁ := detEqUpdateRow N w j
  have h₂ := detEqUpdateRow N w k
  calc N.det * (w j * w' k + w k * w' j) = (N.det * w j) * w' k + (N.det * w k) * w' j := by ring
    _ = (∑ i, (N.updateRow i w).det * N i j) * w' k + (∑ i, (N.updateRow i w).det * N i k) * w' j := by
      rw [h₁, h₂]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

public theorem derivationCondition_12 : DerivationCondition_13 := by
  intro g M s T R U _ _ hR _ t
  obtain ⟨groupInProof_4, hFinrankIdentity_4⟩ : ∃ groupInProof_4 : CharZeroDerivationRankGermData g M → subalgebraOpens g,
      ∀ c, groupInProof_4 c = subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M c) := ⟨_, fun _ => rfl⟩
  have hu : ∀ c, derivationInProof_42 g t (T.ρ (X (.inl c))) =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (groupInProof_4 (T.hConeEquiv c)) := fun c => by
    rw [T.hInlEqAlgebraMap, hFinrankIdentity_4]
    exact Arithmetic.MatrixConditionSubmonoidSingleData.Derivation.derivationDerivation _ _
  obtain ⟨PB, logHeightInProof_8⟩ : ∃ PB : CharZeroDerivationRankGermData g M → (coneInProof_16 T R U).E → (coneInProof_16 T R U).E → subalgebraOpens g,
      ∀ a e e', PB a e e' = ∑ c, subalgebraOpens_25 R a e e' c * groupInProof_4 c := ⟨_, fun _ _ _ => rfl⟩
  have hP : ∀ (a : T.cone.θ) (e e' : (coneInProof_16 T R U).E), (coneInProof_16 T R U).conjIdentity (fun l => T.ρ (X l)) a
      (fun l => derivationInProof_42 g t (T.ρ (X l))) e e' =
        algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (PB (T.hConeEquiv a) e e') := by
    intro a e e'
    rw [logHeightInProof_8, map_sum, ← Equiv.sum_comp T.hConeEquiv]
    unfold ConeFintypeDecEqLabelData.conjIdentity
    exact Finset.sum_congr rfl fun c _ => by
      rw [← aevalIdentity_331, coneEqAlgebraMap T U a e e' c]
      dsimp only
      rw [hu, map_mul]
  have hOpensCone : ∀ (p : opensInProof g) (a : CharZeroDerivationRankGermData g M) (e e' : (coneInProof_16 T R U).E),
      subalgebraInProof_12.valueImpl p (PB a e e') = t.elim 0 fun q => p.1 none ^ 4 * (2 * Real.pi * I) *
        (2 ^ g * expInProof M (matrixInProof_68 p.1) a ^ 2 *
          (prodCexp_4 (matrixInProof_68 p.1) e q.1.1 * prodCexp_4 (matrixInProof_68 p.1) e' q.1.2 +
            prodCexp_4 (matrixInProof_68 p.1) e q.1.2 * prodCexp_4 (matrixInProof_68 p.1) e' q.1.1)) := by
    intro p a e e'
    have hτ : SiegelImpl (matrixInProof_68 p.1) := p.2
    have arithmeticCondition_166 := (hR a e e').2 _ hτ
    have h₁ : ∑ c, aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M)
        (expInProof M (matrixInProof_68 p.1))) (R a e e' c) * expInProof M (matrixInProof_68 p.1) c = 0 := arithmeticCondition_166.1
    have h₂ : ∀ j k, 2 ^ g * expInProof M (matrixInProof_68 p.1) a ^ 2 *
        (prodCexp_4 (matrixInProof_68 p.1) e j * prodCexp_4 (matrixInProof_68 p.1) e' k +
          prodCexp_4 (matrixInProof_68 p.1) e k * prodCexp_4 (matrixInProof_68 p.1) e' j) =
        ∑ c, aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M)
          (expInProof M (matrixInProof_68 p.1))) (R a e e' c) * prodCexp {j, k} M (matrixInProof_68 p.1) 0 c := arithmeticCondition_166.2
    rw [logHeightInProof_8, map_sum]
    have htermImpl : ∀ c, subalgebraInProof_12.valueImpl p (subalgebraOpens_25 R a e e' c * groupInProof_4 c) = p.1 none ^ 3 *
        (aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) (expInProof M (matrixInProof_68 p.1)))
          (R a e e' c) * subalgebraInProof_12.valueImpl p (groupInProof_4 c)) := fun c => by
      rw [map_mul, subalgebraEqAeval hR p a e e' c, mul_assoc]
    simp only [htermImpl]
    simp only [hFinrankIdentity_4, subalgebraEqElim, ← Finset.mul_sum]
    cases t with
    | none =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₁, mul_zero]
    | some q =>
      simp only [Option.elim_none, Option.elim_some]
      rw [h₂ q.1.1 q.1.2]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  intro a e e'
  refine ⟨?_, fun b => ?_, fun E₀ => ?_⟩
  ·
    rw [hP, hP]
    congr 1
    apply fEqG_16
    intro p
    rw [hOpensCone, hOpensCone]
    cases t with
    | none => rfl
    | some q => simp only [Option.elim_none, Option.elim_some]; ring
  ·
    have hB : expInProof_5 M (T.hConeEquiv b) ^ 2 * PB (T.hConeEquiv a) e e' = expInProof_5 M (T.hConeEquiv a) ^ 2 * PB (T.hConeEquiv b) e e' := by
      apply fEqG_16
      intro p
      simp only [map_mul, map_pow, subalgebraEqMatrix]
      rw [hOpensCone, hOpensCone]
      cases t with
      | none => simp
      | some q => simp only [Option.elim_none, Option.elim_some]; ring
    have h := congrArg (algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)) hB
    simp only [map_mul, map_pow] at h
    rw [hP, hP]
    show T.ρ (X (.inl b)) ^ 2 * _ = T.ρ (X (.inl a)) ^ 2 * _
    rw [T.hInlEqAlgebraMap, T.hInlEqAlgebraMap]
    exact h
  ·
    let mvPowerSeriesFac : opensInProof g → Matrix (Fin g) (Fin g) ℂ := fun p =>
      Matrix.of fun i j => prodCexp_4 (matrixInProof_68 p.1) (E₀ i) j
    have hupd : ∀ (p : opensInProof g) j, matrixDet_5 M (matrixInProof_68 p.1) (Subtype.val ∘ Function.update E₀ j e) =
        ((mvPowerSeriesFac p).updateRow j fun k => prodCexp_4 (matrixInProof_68 p.1) e k).det := by
      intro p j
      unfold matrixDet_5
      congr 1
      ext i k
      simp only [of_apply, updateRow_apply, Function.comp_apply]
      split_ifs with h
      · subst h
        show prodCexp {k} M (matrixInProof_68 p.1) 0 (Function.update E₀ i e i).1 =
          prodCexp {k} M (matrixInProof_68 p.1) 0 e.1
        simp
      · show prodCexp {k} M (matrixInProof_68 p.1) 0 (Function.update E₀ j e i).1 =
          prodCexp {k} M (matrixInProof_68 p.1) 0 (E₀ i).1
        simp [h]
    have hB : subalgebraOpens_4 M (Subtype.val ∘ E₀) * PB (T.hConeEquiv a) e e' =
        ∑ j, subalgebraOpens_4 M (Subtype.val ∘ Function.update E₀ j e) * PB (T.hConeEquiv a) (E₀ j) e' := by
      apply fEqG_16
      intro p
      rw [map_mul, map_sum]
      simp only [map_mul, subalgebraEqMatrixDet, hupd, hOpensCone]
      have hA : matrixDet_5 M (matrixInProof_68 p.1) (Subtype.val ∘ E₀) = (mvPowerSeriesFac p).det := rfl
      rw [hA]
      cases t with
      | none => simp
      | some q =>
        simp only [Option.elim_none, Option.elim_some]
        have hc := detEqUpdateRow_2 (mvPowerSeriesFac p) (fun k => prodCexp_4 (matrixInProof_68 p.1) e k)
          (fun k => prodCexp_4 (matrixInProof_68 p.1) e' k) q.1.1 q.1.2
        calc p.1 none ^ (g + 2) * (mvPowerSeriesFac p).det * (p.1 none ^ 4 * (2 * Real.pi * I) *
              (2 ^ g * expInProof M (matrixInProof_68 p.1) (T.hConeEquiv a) ^ 2 *
                (prodCexp_4 (matrixInProof_68 p.1) e q.1.1 * prodCexp_4 (matrixInProof_68 p.1) e' q.1.2 +
                  prodCexp_4 (matrixInProof_68 p.1) e q.1.2 * prodCexp_4 (matrixInProof_68 p.1) e' q.1.1)))
            = (p.1 none ^ (g + 2) * (p.1 none ^ 4 * (2 * Real.pi * I) *
                (2 ^ g * expInProof M (matrixInProof_68 p.1) (T.hConeEquiv a) ^ 2))) *
              ((mvPowerSeriesFac p).det * (prodCexp_4 (matrixInProof_68 p.1) e q.1.1 * prodCexp_4 (matrixInProof_68 p.1) e' q.1.2 +
                prodCexp_4 (matrixInProof_68 p.1) e q.1.2 * prodCexp_4 (matrixInProof_68 p.1) e' q.1.1)) := by ring
          _ = _ := by
            rw [hc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by simp only [mvPowerSeriesFac, of_apply]; ring
    have h := congrArg (fun z => (T.c : FractionRingSubalgebraOpensCarrier g) * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) z) hB
    simp only [map_mul, map_sum, Finset.mul_sum] at h
    have hD : ∀ E : Fin g → (coneInProof_16 T R U).E, aeval (fun l => T.ρ (X l)) ((coneInProof_16 T R U).D E) =
        T.c * algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_4 M (Subtype.val ∘ E)) := fun E => by
      rw [← aevalIdentity_331]
      exact T.hAlgebraMapIdentity _
    simp only [ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity, hD, hP]
    rw [mul_assoc, h]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

end Arithmetic.AbelianHeights.ThetaNullHeight.ModelConditionCondition
