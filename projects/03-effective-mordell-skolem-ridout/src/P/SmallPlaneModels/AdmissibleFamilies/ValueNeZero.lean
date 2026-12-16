module
public import P.SmallPlaneModels.SectionLatticeNorms.NatDegreeMonomialLeAsSumRange
public import P.SmallPlaneModels.ChartEquations.Polynomial
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNatDegree

@[expose] public section

noncomputable section

open Polynomial NumberField
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace subringInProof_31

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem valueGt : LiftsIffSetRangeCondition fun o => (valueImpl o : subringInProof_31 F H →+* F o) := by
  intro r hr
  exact Subtype.ext (funext hr)

private theorem valueMembership (P D : (subringInProof_31 F H)[X]) (s : Ω → ℕ) (i : ℕ) :
    (fun o => (X ^ s o * (C (D.map (valueImpl o)).leadingCoeff⁻¹ * P.map (valueImpl o))).coeff i) ∈
      subringInProof_31 F H := by
  refine yMemSubring (α := Fin (P.natDegree + 1) × Fin (D.natDegree + 1))
    (fun differentiableOnIdentity => ⟨fun o => (P.coeff differentiableOnIdentity.1).1 o * ((D.coeff differentiableOnIdentity.2).1 o)⁻¹,
      (subringInProof_31 F H).mul_mem (P.coeff differentiableOnIdentity.1).2 (detDistinct (D.coeff differentiableOnIdentity.2).2)⟩) fun o => ?_
  rw [coeff_X_pow_mul', coeff_C_mul, coeff_map]
  split_ifs with h
  · by_cases hk : i - s o ≤ P.natDegree
    · refine Or.inr ⟨(⟨i - s o, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (valueImpl o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, mul_comm]
      rfl
    · exact Or.inl (by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk), map_zero, mul_zero])
  · exact Or.inl rfl

private theorem valueLeNatDegree (P : (subringInProof_31 F H)[X]) (o : Ω) (s : ℕ) (a : F o) :
    (X ^ s * (C a * P.map (valueImpl o))).natDegree ≤ s + P.natDegree :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans natDegree_map_le))

private theorem natDegreeLeadingCoeff_2 {K : Type} [Field K] {p : K[X]} (hp : p ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    CoeffNatDegreeCondition N (X ^ (N - p.natDegree) * (C p.leadingCoeff⁻¹ * p)) := by
  have hc : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hp)
  have hm : (C p.leadingCoeff⁻¹ * p).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp))
  refine coeffNatDegreeLeRfl ((monic_X_pow _).mul hm) ?_
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, natDegree_C_mul hc]
  omega

theorem evalDistinct_4 (D P : (subringInProof_31 F H)[X]) (hD : ∀ o, D.map (valueImpl o) ≠ 0) (Q : ∀ o, (F o)[X])
    (hQ : ∀ o, Q o * D.map (valueImpl o) = P.map (valueImpl o)) :
    ∃ q : (subringInProof_31 F H)[X], ∀ o, q.map (valueImpl o) = Q o := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (valueImpl o)).natDegree
  have hpad : ∀ o, CoeffNatDegreeCondition D.natDegree (X ^ s o * (C (D.map (valueImpl o)).leadingCoeff⁻¹ * D.map (valueImpl o))) :=
    fun o => natDegreeLeadingCoeff_2 (hD o) natDegree_map_le
  obtain ⟨D', -, hD'⟩ := aevalEqPolynomial_3
    (fun o => X ^ s o * (C (D.map (valueImpl o)).leadingCoeff⁻¹ * D.map (valueImpl o))) _ (fun o => (hpad o).2)
    (valueMembership D D s)
  obtain ⟨P', -, hP'⟩ := aevalEqPolynomial_3
    (fun o => X ^ s o * (C (D.map (valueImpl o)).leadingCoeff⁻¹ * P.map (valueImpl o))) (D.natDegree + P.natDegree)
    (fun o => (valueLeNatDegree P o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (valueMembership P D s)
  have hmonImpl : CoeffNatDegreeCondition D.natDegree D' := valueGt.transitionMapMinpolyBound fun o => by
    rw [hD']
    exact hpad o
  refine ⟨P' /ₘ D', fun o => ?_⟩
  rw [map_divByMonic _ hmonImpl.orderEqLeadingCoeff, hD', hP', ← hQ o,
    show ∀ a b c d : (F o)[X], a * (b * (c * d)) = a * (b * d) * c from fun _ _ _ _ => by ring,
    mul_divByMonic_cancel_left _ (hpad o).orderEqLeadingCoeff]

theorem existsSubringNatDegree (D : (subringInProof_31 F H)[X]) (hD : ∀ o, D.map (valueImpl o) ≠ 0) :
    ∃ l : (subringInProof_31 F H)[X], CoeffCondition_11 D.natDegree l D := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (valueImpl o)).natDegree
  obtain ⟨l, -, hl⟩ := aevalEqPolynomial_3
    (fun o => X ^ s o * (C (D.map (valueImpl o)).leadingCoeff⁻¹ * (1 : (subringInProof_31 F H)[X]).map (valueImpl o)))
    (D.natDegree + (1 : (subringInProof_31 F H)[X]).natDegree)
    (fun o => (valueLeNatDegree 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _)) (valueMembership 1 D s)
  refine ⟨l, valueGt.unfoldPolynomial fun o => ?_⟩
  unfold CoeffCondition_11
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (natDegreeLeadingCoeff_2 (hD o) natDegree_map_le).1

private theorem resultantNeZero_9 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y : ∀ o, K o} {n : ℕ} {G : (subringInProof_31 F H)[X][Y]} (hG : CoeffNatDegreeCondition n G)
    (hxy : ∀ o, TranscendentalTranscendentalMonic (x o) (y o) (G.map (mapRingHom (valueImpl o)))) (D : (subringInProof_31 F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (valueImpl o))) ≠ 0) (o : Ω) :
    (resultant G D n D.natDegree).map (valueImpl o) ≠ 0 := by
  have := (hxy o).instFiniteDimensionalFractionRing
  have hnorm := (hxy o).aevalEqNorm (D.map (mapRingHom (valueImpl o))) natDegree_map_le
  rw [(hG.map _).natDegreeEqDegree, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hD o hnorm

theorem mapRingHomIdentity_17 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n : ℕ}
    (hn : 0 < n) {G : (subringInProof_31 F H)[X][Y]} (hG : CoeffNatDegreeCondition n G)
    (hxy : ∀ o, TranscendentalTranscendentalMonic (x o) (y o) (G.map (mapRingHom (valueImpl o)))) (D E : (subringInProof_31 F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (valueImpl o))) ≠ 0) (Q : ∀ o, (F o)[X][Y])
    (hdegImpl : ∀ o, (Q o).degree < n)
    (hQ : ∀ o, aevalAeval (x o) (y o) (Q o * D.map (mapRingHom (valueImpl o)) - E.map (mapRingHom (valueImpl o))) = 0) :
    ∃ q : (subringInProof_31 F H)[X][Y], ∀ o, q.map (mapRingHom (valueImpl o)) = Q o := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G D hG.2 le_rfl (Or.inl hn.ne')
  have hr := resultantNeZero_9 hG hxy D hD
  have key : ∀ o, Q o * C ((resultant G D n D.natDegree).map (valueImpl o)) =
      ((E * q) %ₘ G).map (mapRingHom (valueImpl o)) := by
    intro o
    have hMapRingHomIdentity : (G.map (mapRingHom (valueImpl o))).Monic := (hG.map _).orderEqLeadingCoeff
    rw [map_modByMonic _ hG.orderEqLeadingCoeff]
    refine sub_eq_zero.1 ((hxy o).uEqZero ?_ ?_)
    · rw [(hG.map _).natDegreeEqDegree]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C (hr o)]
        exact hdegImpl o
      · exact (degree_modByMonic_lt _ hMapRingHomIdentity).trans_eq
          (by rw [degree_eq_natDegree hMapRingHomIdentity.ne_zero, (hG.map _).natDegreeEqDegree])
    · have hG0Impl := (hxy o).aeval_eq_zero
      have hAevalGtElim := hQ o
      have hB := congrArg (fun u => aevalAeval (x o) (y o) (u.map (mapRingHom (valueImpl o)))) hpq
      have hmodImpl := congrArg (aevalAeval (x o) (y o))
        (modByMonic_add_div ((E * q).map (mapRingHom (valueImpl o))) (G.map (mapRingHom (valueImpl o))))
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, map_sub, hG0Impl, zero_mul,
        add_zero, zero_add, coe_mapRingHom] at hB hmodImpl hAevalGtElim ⊢
      rw [hmodImpl]
      linear_combination (aevalAeval (x o) (y o) (q.map (mapRingHom (valueImpl o)))) * hAevalGtElim -
        (aevalAeval (x o) (y o) (Q o)) * hB
  have hcoefImpl : ∀ j, ∃ qjImpl : (subringInProof_31 F H)[X], ∀ o, qjImpl.map (valueImpl o) = (Q o).coeff j := fun j =>
    evalDistinct_4 _ (((E * q) %ₘ G).coeff j) hr (fun o => (Q o).coeff j) fun o => by
      have := congrArg (fun u => u.coeff j) (key o)
      simpa [coeff_mul_C, coeff_map] using this
  choose qjImpl hqjImpl using hcoefImpl
  refine ⟨∑ j ∈ Finset.range n, monomial j (qjImpl j), fun o => Polynomial.ext fun j => ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial, coe_mapRingHom, hqjImpl,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((hdegImpl o).trans_le (by exact_mod_cast not_lt.1 hj))).symm

private theorem isCoprimeInProof_21 {k K : Type} [Field k] [Field K] (ι : k →+* K) (p : k[X]) {r : k[X]}
    (hr : r ≠ 0) {s : K} (hs : ∀ χ : k[X], χ.Monic → χ.eval₂ ι s ≠ 0) :
    IsCoprime (p.map ι - C s) (r.map ι) := by
  have := (AdjoinRoot.powerBasis hr).finite
  obtain ⟨χ, hOptionEquivLeftEqBy, hχ⟩ := IsIntegral.of_finite k (AdjoinRoot.mk r p)
  obtain ⟨u, hu⟩ : r ∣ χ.comp p := by
    rw [← AdjoinRoot.mk_eq_zero, comp, hom_eval₂]
    exact hχ
  have hmC : (mapRingHom ι).comp C = C.comp ι := RingHom.ext fun a => by simp
  have e1 : (χ.map (C.comp ι)).eval (p.map ι) = r.map ι * u.map ι := by
    rw [eval_map, ← Polynomial.map_mul, ← hu, comp, ← coe_mapRingHom, hom_eval₂, hmC]
  have e2 : (χ.map (C.comp ι)).eval (C s) = C (χ.eval₂ ι s) := by
    rw [eval_map, hom_eval₂]
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (p.map ι) (C s) (χ.map (C.comp ι))
  rw [e1, e2] at hd
  have hc : C (χ.eval₂ ι s)⁻¹ * C (χ.eval₂ ι s) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (hs χ hOptionEquivLeftEqBy), C_1]
  exact ⟨-(C (χ.eval₂ ι s)⁻¹ * d), C (χ.eval₂ ι s)⁻¹ * u.map ι, by
    linear_combination (C (χ.eval₂ ι s)⁻¹) * hd + hc⟩

private theorem resultantNeZero_6 {k : Type} [Field k] {p r : k[X]} {m d : ℕ} (hm : 0 < m)
    (hp : CoeffNatDegreeCondition m p) (hr : r ≠ 0) (hd : r.natDegree ≤ d) {c e : k} (hc : c ≠ 0) :
    resultant (p.map C - C (C c * X + C e)) (r.map C) m d ≠ 0 := by
  set f : k[X][X] := p.map C - C (C c * X + C e)
  have hf : CoeffNatDegreeCondition m f := by
    refine ⟨?_, (natDegree_sub_le_of_le (natDegree_map_le.trans hp.2) (natDegree_C _).le).trans
      (max_le le_rfl (Nat.zero_le _))⟩
    rw [coeff_sub, coeff_map, hp.1, map_one, coeff_C_of_ne_zero hm.ne', sub_zero]
  have hrd : (r.map C).natDegree = r.natDegree := natDegree_map_eq_of_injective C_injective _
  obtain ⟨j, rfl⟩ : ∃ j, d = (r.map C).natDegree + j := ⟨d - r.natDegree, by omega⟩
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.1, one_pow, one_mul]
  set ψ := algebraMap k[X] (FractionRing k[X])
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hfm : (f.map ψ).natDegree = m := (hf.map ψ).natDegreeEqDegree
  have hrm : ((r.map C).map ψ).natDegree = (r.map C).natDegree := natDegree_map_eq_of_injective hψ _
  have hcop : IsCoprime (f.map ψ) ((r.map C).map ψ) := by
    have h1 : f.map ψ = p.map (ψ.comp C) - C (ψ (C c * X + C e)) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_map, map_C]
    have h2 : (r.map C).map ψ = r.map (ψ.comp C) := Polynomial.map_map _ _ _
    rw [h1, h2]
    refine isCoprimeInProof_21 _ p hr fun χ hχ h0 => hχ.ne_zero ?_
    rw [← hom_eval₂, ← comp, map_eq_zero_iff _ hψ] at h0
    have hX : (C c * X + C e).comp (C c⁻¹ * (X - C e)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
    rw [← comp_X (p := χ), ← hX, ← comp_assoc, h0, zero_comp]
  have := resultant_ne_zero _ _ hcop
  rw [hfm, hrm, resultant_map_map] at this
  exact fun h0 => this (by rw [h0, map_zero])

theorem valueNeZero_78 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {G : (subringInProof_31 F H)[X][Y]} (hG : CoeffNatDegreeCondition n G)
    (hxy : ∀ o, TranscendentalTranscendentalMonic (x o) (y o) (G.map (mapRingHom (valueImpl o)))) {π : (subringInProof_31 F H)[X]}
    (hπ : CoeffNatDegreeCondition m π) {b ρ ρ' : subringInProof_31 F H} (hρ : ρ * ρ' = 1) (E : (subringInProof_31 F H)[X][Y])
    (hE : ∀ o, aevalAeval (x o) (y o) (E.map (mapRingHom (valueImpl o))) ≠ 0) :
    ∃ (U : (subringInProof_31 F H)[X][Y]) (D : (subringInProof_31 F H)[X]), (∀ o, D.map (valueImpl o) ≠ 0) ∧
      G ∣ U * E - C (D.comp (C ρ' * (π - C b))) := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G E hG.2 le_rfl (Or.inl hn.ne')
  have hr := resultantNeZero_9 hG hxy E hE
  set r := resultant G E n E.natDegree
  set subringInProof_522 : (subringInProof_31 F H)[X][X] := π.map C - C (C ρ * X + C b)
  have numberFieldHouse_2 : subringInProof_522.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  obtain ⟨a', b', -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant subringInProof_522 (r.map C) numberFieldHouse_2 natDegree_map_le (Or.inl hm.ne')
  set w : (subringInProof_31 F H)[X] := C ρ' * (π - C b)
  set φ : (subringInProof_31 F H)[X][X] →+* (subringInProof_31 F H)[X] := eval₂RingHom (compRingHom w) X
  have hPolynomialEqEval : ∀ s : (subringInProof_31 F H)[X], φ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [φ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have hConstantCoeffEqZero : ∀ s : (subringInProof_31 F H)[X], φ (C s) = s.comp w := fun s => by
    simp [φ]
  have hRenameIdentity_5 : φ subringInProof_522 = 0 := by
    have hLamBound_4 : C ρ * C ρ' = (1 : (subringInProof_31 F H)[X]) := by rw [← C_mul, hρ, C_1]
    simp only [subringInProof_522, map_sub, hPolynomialEqEval, hConstantCoeffEqZero, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C b)) * hLamBound_4
  have hcomp : (resultant subringInProof_522 (r.map C) m r.natDegree).comp w = r * φ b' := by
    have := congrArg φ hab
    rw [map_add, map_mul, map_mul, hRenameIdentity_5, zero_mul, zero_add, hPolynomialEqEval, hConstantCoeffEqZero] at this
    exact this.symm
  refine ⟨C (φ b') * q, resultant subringInProof_522 (r.map C) m r.natDegree, fun o => ?_,
    ⟨-(C (φ b') * p), ?_⟩⟩
  · have hc : valueImpl o ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant subringInProof_522 (r.map C) m r.natDegree).map (valueImpl o) =
        resultant ((π.map (valueImpl o)).map C - C (C (valueImpl o ρ) * X + C (valueImpl o b)))
          ((r.map (valueImpl o)).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [subringInProof_522, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact resultantNeZero_6 hm (hπ.map _) (hr o) natDegree_map_le hc
  · rw [hcomp, C_mul]
    linear_combination (C (φ b')) * hpq

end subringInProof_31

end Arithmetic.CurveReduction
