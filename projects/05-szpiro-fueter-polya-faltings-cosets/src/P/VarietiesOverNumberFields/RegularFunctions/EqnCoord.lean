module
public import P.VarietiesOverNumberFields.RegularFunctions.PointConditionCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

noncomputable section

namespace Arithmetic.CompleteVarieties.PointConditionCondition_14
open AlgebraicGeometry Arithmetic.V.SchemeSetting Variety Cardinal

variable {k : Type} [Field k] (V : SchemeToBaseSpecToBaseData k)

private def subalgebraInProof_72 (x : V.X) : Fin (V.M + 1) := (V.hChartMembership x).choose

private theorem xMemChart_2 (x : V.X) : x ∈ (V.chartImpl (subalgebraInProof_72 V x)).1 :=
  (V.hChartMembership x).choose_spec

private theorem coordDivNeZero {x : V.X} {a b : Fin (V.M + 1)} (ha : x ∈ (V.chartImpl a).1)
    (hb : x ∈ (V.chartImpl b).1) :
    Variety.IsUnitAt (V := toBaseDim_2 V) x (V.coord a / V.coord b) := by
  refine ⟨div_ne_zero (V.coordNeZero a) (V.coordNeZero b), (V.chartIffMvPolynomial b x).1 hb a, ?_⟩
  rw [inv_div]
  exact (V.chartIffMvPolynomial a x).1 ha b

private def eqnCoord : (toBaseDim_2 V).Divisor where
  eqn x := V.coord 0 / V.coord (subalgebraInProof_72 V x)
  locally x := ⟨(V.chartImpl (subalgebraInProof_72 V x)).1, xMemChart_2 V x, fun y hy => by
    rw [div_div_div_cancel_left' _ _ (V.coordNeZero 0)]
    exact coordDivNeZero V (xMemChart_2 V y) hy⟩

private theorem eqnCoord_3 : EqnConditionChartCondition V (eqnCoord V) := by
  intro b x hx
  change Variety.IsUnitAt (V := toBaseDim_2 V) x
    (V.coord 0 / V.coord b / (V.coord 0 / V.coord (subalgebraInProof_72 V x)))
  rw [div_div_div_cancel_left' _ _ (V.coordNeZero 0)]
  exact coordDivNeZero V (xMemChart_2 V x) hx

private theorem eqnCoordCoord (i : Fin (V.M + 1)) :
    (eqnCoord V).WittVectorMvPolynomialCondition 1 (V.coord i / V.coord 0) := by
  intro x
  change RegAt x (V.coord i / V.coord 0 * (V.coord 0 / V.coord (subalgebraInProof_72 V x)) ^ 1)
  rw [pow_one, div_mul_div_cancel₀ (V.coordNeZero 0)]
  exact (V.chartIffMvPolynomial _ x).1 (xMemChart_2 V x) i

private theorem genericPointMemChart : genericPoint V.X ∈ (V.chartImpl 0).1 :=
  (V.chartIffMvPolynomial 0 _).2 fun _ => regAtGenericPoint _

private theorem isAlgebraicGtCoord (hS : IsDomainIsFractionRingCondition) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord 0)) V.K := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab, hb, hba⟩ := hS k (toBaseDim_2 V) (V.chartImpl 0) (genericPoint V.X) f
    (genericPointMemChart V) (regAtGenericPoint f)
  have ha' := (V.hChartIff 0 a).1 fun y hy => (hab y hy).1
  have hb' := (V.hChartIff 0 b).1 fun y hy => (hab y hy).2
  refine ⟨Polynomial.C ⟨b, hb'⟩ * Polynomial.X - Polynomial.C ⟨a, ha'⟩, fun h => hb.1 ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simpa using congrArg Subtype.val h1
  · simp [hba]

private theorem lamNeAlgebraicIndependent [NumberField k] (hS : IsDomainIsFractionRingCondition)
    (hA : NumberFieldEqnConditionCondition) : ∃ τ : Fin V.dim → V.K, AlgebraicIndependent k τ ∧
      ∀ l, ∃ i, τ l = V.coord i / V.coord 0 := by
  have := isAlgebraicGtCoord V hS
  have : FaithfulSMul k V.K :=
    (faithfulSMul_iff_algebraMap_injective k V.K).2 (algebraMap k V.K).injective
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := k)
    (Set.range fun i => V.coord i / V.coord 0)
  obtain ⟨q, s, 𝒜, -, -⟩ := hA k (toBaseDim_2 V) Empty Empty.elim
  have hτ : AlgebraicIndependent k (𝒜.t 0 ∘ 𝒜.base) := 𝒜.independent.extendScalars k
  have hle : #(Fin V.dim) ≤ #t := hτ.cardinalMk_le_trdeg.trans_eq ht.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hle
  refine ⟨fun l => (e l : V.K), ht.1.comp e e.injective, fun l => ?_⟩
  obtain ⟨i, hi⟩ := htsImpl (e l).2
  exact ⟨i, hi.symm⟩

private theorem existsEqnCoord [NumberField k] (hS : IsDomainIsFractionRingCondition) (hA : NumberFieldEqnConditionCondition) :
    ∃ σ, (eqnCoord V).AlgebraicIndependentDimCondition 1 σ := by
  obtain ⟨τ, hτ, tendstoAtTop_25⟩ := lamNeAlgebraicIndependent V hS hA
  refine ⟨Fin.cons (1 : V.K) τ, one_pos, by simp, fun l => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) l
    · have h := eqnCoordCoord V 0
      rwa [div_self (V.coordNeZero 0)] at h
    · obtain ⟨i, hi⟩ := tendstoAtTop_25 j
      simpa [hi] using eqnCoordCoord V i
  · convert hτ using 1
    funext l
    simp

end Arithmetic.CompleteVarieties.PointConditionCondition_14

namespace Arithmetic.CompleteVarieties

public theorem eqnCoord_2 : PointConditionCondition_14 := by
  intro hS hA _ hB k _ _ V
  obtain ⟨σ, hσ⟩ := PointConditionCondition_14.existsEqnCoord V hS hA
  exact ⟨PointConditionCondition_14.eqnCoord V, PointConditionCondition_14.eqnCoord_3 V,
    hB k (toBaseDim_2 V) _ 1 σ hσ⟩

end Arithmetic.CompleteVarieties
