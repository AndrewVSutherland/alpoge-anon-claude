import P.DiophantineApplications.SectorPacking.NormLePow

noncomputable section
namespace Arithmetic.Deduction.AnySector
open MvPolynomial Arithmetic.Deduction.BinaryValues Arithmetic.Deduction.SectorPacking OfAlgHomApplyExistsRatGtTheory
  ExistsMemOfNeNilNumEqZeroTheory

namespace ExistsMemOfNeNilExistsDualEqOneTheory

def toFunCoeff_2 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : BinaryPolynomial :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

theorem evalIdentity_267 (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (toFunCoeff_2 φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [toFunCoeff_2, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem evalIdentity_84 (g : BinaryPolynomial) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

theorem finCasesGt_2 (z : ℤ × ℤ) :
    (fun i => ((![(z.1 : ℚ), (z.2 : ℚ)] i : ℚ) : ℝ)) = ![(z.1 : ℝ), (z.2 : ℝ)] := by
  funext i
  fin_cases i <;> simp

def mvPolynomialInProof_821 (p : cardCharZero) (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  natDegreeNeEval (((p.a : ℝ) * p.d - p.b * p.c) * p.d) (((p.a : ℝ) * p.d - p.b * p.c) * (p.d * k - p.b))
    (-(((p.a : ℝ) * p.d - p.b * p.c) * p.c)) (((p.a : ℝ) * p.d - p.b * p.c) * (p.a - p.c * k))

theorem evalIdentity_439 (p : cardCharZero) (k x y : ℕ) :
    (fun i => eval ![(x : ℝ), (y : ℝ)] (mvPolynomialInProof_821 p k i)) =
      ![((normLePow p k x y).1 : ℝ), ((normLePow p k x y).2 : ℝ)] := by
  funext i
  fin_cases i <;> simp [mvPolynomialInProof_821, normLePow, totalDegreeInProof_3] <;> ring

theorem evalEqY (p : cardCharZero) (k : ℕ) (y : Fin 2 → ℝ) :
    (fun i => eval ![((p.a : ℝ) - k * p.c) * y 0 + ((p.b : ℝ) - k * p.d) * y 1,
      (p.c : ℝ) * y 0 + p.d * y 1] (mvPolynomialInProof_821 p k i)) = y := by
  funext i
  fin_cases i <;> simp [mvPolynomialInProof_821]
  · linear_combination y 0 * mulEqOne_72 (R := ℝ) p
  · linear_combination y 1 * mulEqOne_72 (R := ℝ) p

theorem gEqZero_3 (p : cardCharZero) (k : ℕ) (D : MvPolynomial (Fin 2) ℝ)
    (hD : ∀ x y : ℕ, eval ![((normLePow p k x y).1 : ℝ), ((normLePow p k x y).2 : ℝ)] D = 0) : D = 0 := by
  set E := aeval (mvPolynomialInProof_821 p k) D with hE
  have hE0 : E = 0 := by
    set d := E.totalDegree
    refine eq_zero_of_eval_zero_at_prod_finset E
      ![(Finset.range (d + 1)).image (fun i : ℕ => (i : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => (j : ℝ))] ?_ ?_
    · intro i
      have hcard : ((Finset.range (d + 1)).image fun i : ℕ => (i : ℝ)).card = d + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree E 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        omega
      · have hle := degreeOf_le_totalDegree E 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · intro x hx
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![(i : ℝ), (j : ℝ)] := by
        funext m
        fin_cases m
        · simpa using hxi.symm
        · simpa using hxj.symm
      rw [hx', hE, mvPolynomialIdentity_23, evalIdentity_439]
      exact hD i j
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero, ← evalEqY p k y, ← mvPolynomialIdentity_23, ← hE, hE0, map_zero]

end ExistsMemOfNeNilExistsDualEqOneTheory

open ExistsMemOfNeNilExistsDualEqOneTheory in
theorem sectorHSdef : CutOutInWeightDegreeTwoCondition := by
  intro argumentInProof_3 conjInProof_3 s t f hst hf
  have hS := argumentInProof_3 s t hst
  set S : Set (ℚ × ℚ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t} with hSdef
  have hToSubringIff : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ↔ ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t := by
    intro z
    simp only [hSdef, Set.mem_ofPred_eq, Rat.cast_intCast]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := toFunCoeff_2 φ f with hArgIdentity
  have hvalImpl : ∀ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t →
      (val F z : ℝ) = eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz
    obtain ⟨n, hn⟩ := hf.mapsTo hz
    simp only at hn
    rw [val, ev, hArgIdentity, evalIdentity_267, finCasesGt_2, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  obtain ⟨P, hNeInProof, errInProof_14⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P hNeInProof
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have hSubmoduleIdentity_18 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have hFMemIntermediateField : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    refine gEqZero_3 p k _ fun x y => ?_
    have hz := (hToSubringIff _).1 ((errInProof_14 _).2 ⟨p, hpP, addMembershipPosMem hSubmoduleIdentity_18 x y⟩)
    have hm := evalIdentity_84 F ![((normLePow p k x y).1 : ℚ), ((normLePow p k x y).2 : ℚ)]
    rw [finCasesGt_2] at hm
    rw [map_sub, hm, ← hvalImpl _ hz, val, ev, sub_self]
  have hMatrixSubmoduleIdentity : BijOnRangeCondition F S := by
    refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hf.mapsTo ((hToSubringIff z).1 hz)
      refine ⟨n, ?_⟩
      have h := hvalImpl z ((hToSubringIff z).1 hz)
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · have h : eval ![(z.1 : ℝ), (z.2 : ℝ)] f = eval ![(w.1 : ℝ), (w.2 : ℝ)] f := by
        rw [← hvalImpl z ((hToSubringIff z).1 hz), ← hvalImpl w ((hToSubringIff w).1 hw), hzw]
      exact hf.injOn ((hToSubringIff z).1 hz) ((hToSubringIff w).1 hw) h
    · rintro y ⟨n, rfl⟩
      obtain ⟨z, hz, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨z, (hToSubringIff z).2 hz, ?_⟩
      have h := hvalImpl z hz
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [hFMemIntermediateField, hm, conjInProof_3 F S hS hMatrixSubmoduleIdentity]

end Arithmetic.Deduction.AnySector
