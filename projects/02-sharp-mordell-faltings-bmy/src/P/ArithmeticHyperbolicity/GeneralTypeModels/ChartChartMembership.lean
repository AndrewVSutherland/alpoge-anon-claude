import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace chartChartMembership

open IsLocalRing

theorem submoduleEqTop_5 {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {m n : ℕ}
    (v : Fin (m + 1) → V) (w : Fin n → V) (hvImpl : Submodule.span k (Set.range v) = ⊤)
    (hw : Submodule.span k (Set.range w) = ⊤) :
    ∃ σ : Fin n → Fin (m + 1), Submodule.span k (Set.range (v ∘ σ)) = ⊤ := by
  classical
  have : Module.Finite k V := ⟨⟨Finset.univ.image w, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hw]⟩⟩
  have hfin : Module.finrank k V ≤ n := by
    have := finrank_range_le_card (R := k) w
    rwa [Set.finrank, hw, finrank_top, Fintype.card_fin] at this
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ := exists_linearIndependent' k v
  have : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ ≤ n := hli.fintype_card_le_finrank.trans hfin
  let e := Fintype.equivFin κ
  refine ⟨fun j => if h : j.val < Fintype.card κ then a (e.symm ⟨j, h⟩) else 0, ?_⟩
  rw [eq_top_iff, ← hvImpl, ← hspanImpl]
  apply Submodule.span_mono
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨e x, (e x).2.trans_le hk⟩, ?_⟩
  simp [(e x).2]

theorem idealIffSubmodule {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*}
    (u : ι → R) (hu : ∀ i, u i ∈ maximalIdeal R) :
    Ideal.span (Set.range u) = maximalIdeal R ↔
      Submodule.span (ResidueField R)
        (Set.range fun i => ((maximalIdeal R).toCotangent ⟨u i, hu i⟩ : CotangentSpace R)) = ⊤ := by
  have h1 : (Set.range fun i => ((maximalIdeal R).toCotangent ⟨u i, hu i⟩ : CotangentSpace R)) =
      (maximalIdeal R).toCotangent '' Set.range fun i => (⟨u i, hu i⟩ : maximalIdeal R) := by
    rw [← Set.range_comp]; rfl
  have key : (Submodule.span R (Set.range fun i => (⟨u i, hu i⟩ : maximalIdeal R))).map
      (maximalIdeal R).subtype = Ideal.span (Set.range u) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [h1, CotangentSpace.span_image_eq_top_iff, ← key]
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [h, Submodule.map_top, Submodule.range_subtype]
  · intro h
    rw [h, Submodule.map_top, Submodule.range_subtype]

end chartChartMembership

theorem chartChartMembership : LiftCountCondition_5 := by
  intro hparImpl hcp L K _ _ _ _ X n y htrImpl hLogHeight hy
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra! h; exact hy.1 (funext h)
  classical
  let f' : Fin (X.M + 1) → X.chartImpl b := fun i => ⟨X.x i / X.x b, chartMembership_2 X b i⟩
  let t' : Fin (X.M + 1) → X.chartImpl b := fun i => f' i - algebraMap L (X.chartImpl b) (y i / y b)
  have hcoImpl : ∀ P : MvPolynomial (Fin (X.M + 1)) L,
      ((MvPolynomial.aeval f' P : X.chartImpl b) : K) =
        MvPolynomial.aeval (fun a => X.x a / X.x b) P := by
    intro P
    change (X.chartImpl b).val (MvPolynomial.aeval f' P) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  have hsurj : ∀ a : X.chartImpl b, ∃ P : MvPolynomial (Fin (X.M + 1)) L,
      MvPolynomial.aeval f' P = a := by
    intro a
    have ha : (a : K) ∈ (MvPolynomial.aeval (R := L) fun a => X.x a / X.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, Subtype.ext ((hcoImpl P).trans hP)⟩
  let q : Ideal (X.chartImpl b) := Ideal.span (Set.range t')
  have taylor : ∀ P : MvPolynomial (Fin (X.M + 1)) L, MvPolynomial.aeval f' P -
      algebraMap L (X.chartImpl b) (MvPolynomial.aeval (fun a => y a / y b) P) ∈ q := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p r hp hr =>
      convert q.add_mem hp hr using 1
      simp only [map_add]; ring
    | mul_X p i hp =>
      convert q.add_mem (q.mul_mem_right (f' i) hp)
        (q.mul_mem_left (algebraMap L (X.chartImpl b) (MvPolynomial.aeval (fun a => y a / y b) p))
          (Ideal.subset_span ⟨i, rfl⟩)) using 1
      simp only [map_mul, MvPolynomial.aeval_X, t']; ring
  have hNeInProof : q ≠ ⊤ := by
    intro h
    have h1 : (1 : X.chartImpl b) ∈ q := h ▸ Submodule.mem_top
    obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    choose Q hQ using fun i => hsurj (α i)
    have h0 := hcp L K X y b (∑ i, Q i * (MvPolynomial.X i - MvPolynomial.C (y i / y b)) - 1) hy hb
      (by
        rw [← hcoImpl]
        simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_one,
          hQ]
        change (((∑ i, α i * t' i - 1 : X.chartImpl b)) : K) = 0
        rw [hα, sub_self]; rfl)
    simp at h0
  have hmax : q.IsMaximal := by
    refine ⟨⟨hNeInProof, fun J hJImpl => ?_⟩⟩
    obtain ⟨a, haJ, haq⟩ := SetLike.exists_of_lt hJImpl
    obtain ⟨P, rfl⟩ := hsurj a
    have hl : MvPolynomial.aeval (fun a => y a / y b) P ≠ 0 := by
      intro h0; apply haq; simpa [h0] using taylor P
    have hmem : algebraMap L (X.chartImpl b) (MvPolynomial.aeval (fun a => y a / y b) P) ∈ J := by
      simpa using J.sub_mem haJ (hJImpl.le (taylor P))
    exact Ideal.eq_top_of_isUnit_mem J hmem ((isUnit_iff_ne_zero.2 hl).map _)
  let qs : PrimeSpectrum (X.chartImpl b) := ⟨q, hmax.isPrime⟩
  obtain ⟨z, hz⟩ := hparImpl L K X n b qs htrImpl hLogHeight hmax
  let R := detLog qs
  have supportCoeff_37 : X.chartImpl b ≤ R := fun a ha => aMemLocalRing qs ha
  let _ : Algebra (X.chartImpl b) R := (Subalgebra.inclusion supportCoeff_37).toRingHom.toAlgebra
  have hloc : IsLocalization qs.asIdeal.primeCompl R := by
    rw [isLocalization_iff]
    refine ⟨fun s => ?_, fun r => ?_, fun {a a'} h => ?_⟩
    · refine IsUnit.of_mul_eq_one ⟨((s : X.chartImpl b) : K)⁻¹, localRingMembership s.2⟩
        (Subtype.ext ?_)
      show ((s : X.chartImpl b) : K) * ((s : X.chartImpl b) : K)⁻¹ = 1
      exact mul_inv_cancel₀ (dNeZero s.2)
    · obtain ⟨s, hs, hsr⟩ : ∃ s : X.chartImpl b, s ∉ qs.asIdeal ∧ (s : K) * r ∈ X.chartImpl b := r.2
      refine ⟨(⟨_, hsr⟩, ⟨s, hs⟩), Subtype.ext ?_⟩
      show (r : K) * s = s * r
      ring
    · have : a = a' := Subtype.ext (congrArg (fun x : R => (x : K)) h)
      exact ⟨1, by rw [this]⟩
  have hA : IsNoetherianRing (X.chartImpl b) := by
    apply isNoetherianRing_of_fg
    refine ⟨Finset.univ.image fun i => X.x i / X.x b, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing qs.asIdeal.primeCompl R hA
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R qs.asIdeal
  have hm : ∀ r : R, r ∈ IsLocalRing.maximalIdeal R ↔ (r : K) ∈ idealMvPolynomial_11 X b qs := by
    intro r
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hu
      obtain ⟨s, hs, hsr⟩ : ∃ s : X.chartImpl b, s ∉ qs.asIdeal ∧ (s : K) * r ∈ X.chartImpl b := r.2
      by_cases ha : (⟨_, hsr⟩ : X.chartImpl b) ∈ qs.asIdeal
      · exact ⟨s, _, hs, ha, rfl⟩
      · exfalso; apply hu
        have hr0 : (r : K) ≠ 0 := by
          intro h0
          apply ha
          have : (⟨_, hsr⟩ : X.chartImpl b) = 0 := Subtype.ext (by simp [h0])
          rw [this]; exact Ideal.zero_mem _
        refine IsUnit.of_mul_eq_one ⟨(r : K)⁻¹, ?_⟩ (Subtype.ext (mul_inv_cancel₀ hr0))
        refine ⟨⟨_, hsr⟩, ha, ?_⟩
        show (s : K) * r * (r : K)⁻¹ ∈ X.chartImpl b
        rw [mul_assoc, mul_inv_cancel₀ hr0, mul_one]; exact s.2
    · rintro ⟨s', a, hs', ha, he⟩ hu
      obtain ⟨u, hu1⟩ := hu.exists_right_inv
      obtain ⟨s'', hs'', hsuImpl⟩ : ∃ s : X.chartImpl b, s ∉ qs.asIdeal ∧ (s : K) * u ∈ X.chartImpl b := u.2
      have hK : (r : K) * u = 1 := congrArg (fun x : R => (x : K)) hu1
      have heq : s' * s'' = a * ⟨_, hsuImpl⟩ := Subtype.ext (by
        show (s' : K) * s'' = a * ((s'' : K) * u)
        rw [← he]
        linear_combination (-((s' : K) * s'')) * hK)
      exact (qs.isPrime.mem_or_mem (heq ▸ Ideal.mul_mem_right _ _ ha)).elim hs' hs''
  have hzvImpl : ∀ j, z j ∈ idealMvPolynomial_11 X b qs := fun j => hz ▸ fractionalIdealMembership qs z j
  let matrixInProof_65 : Fin n → R := fun j => ⟨z j, localRingInclusion_2 qs (hzvImpl j)⟩
  have hzmImpl : ∀ j, matrixInProof_65 j ∈ IsLocalRing.maximalIdeal R := fun j => (hm _).2 (hzvImpl j)
  have hspz : Ideal.span (Set.range matrixInProof_65) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ ⟨j, rfl⟩; exact hzmImpl j
    · obtain ⟨e, he, hreImpl⟩ : (r : K) ∈ isUnitGtElim (X.localRingImpl b qs) z := hz ▸ (hm r).1 hr
      rw [Ideal.mem_span_range_iff_exists_fun]
      refine ⟨fun j => ⟨e j, he j⟩, Subtype.ext ?_⟩
      rw [hreImpl]; simp [matrixInProof_65]
  let spanInsert : Fin (X.M + 1) → R := fun i => algebraMap (X.chartImpl b) R (t' i)
  have hChartEqIdeal : (1 : X.chartImpl b) ∉ qs.asIdeal := fun h => hNeInProof ((Ideal.eq_top_iff_one _).2 h)
  have htm : ∀ i, spanInsert i ∈ IsLocalRing.maximalIdeal R := fun i =>
    (hm _).2 ⟨1, t' i, hChartEqIdeal, Ideal.subset_span ⟨i, rfl⟩, one_mul ((t' i : X.chartImpl b) : K)⟩
  have hIdealEqIsLocalRing : Ideal.span (Set.range spanInsert) = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun r hr => ?_
    · rintro _ ⟨i, rfl⟩; exact htm i
    · obtain ⟨s, a, hs, ha, he⟩ := (hm r).1 hr
      obtain ⟨α, hα⟩ := Ideal.mem_span_range_iff_exists_fun.1 (ha : a ∈ Ideal.span (Set.range t'))
      have hmem : algebraMap (X.chartImpl b) R a ∈ Ideal.span (Set.range spanInsert) := by
        rw [← hα, map_sum]
        exact Ideal.sum_mem _ fun i _ => by
          rw [map_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hs0 : ((s : X.chartImpl b) : K) ≠ 0 := dNeZero hs
      have hr : r = ⟨((s : X.chartImpl b) : K)⁻¹, localRingMembership hs⟩ *
          algebraMap (X.chartImpl b) R a := by
        apply Subtype.ext
        show (r : K) = ((s : X.chartImpl b) : K)⁻¹ * a
        rw [← he, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
      rw [hr]; exact Ideal.mul_mem_left _ _ hmem
  obtain ⟨σ, hσ⟩ := chartChartMembership.submoduleEqTop_5 (k := IsLocalRing.ResidueField R)
    (fun i =>
      ((IsLocalRing.maximalIdeal R).toCotangent ⟨spanInsert i, htm i⟩ : IsLocalRing.CotangentSpace R))
    (fun j =>
      ((IsLocalRing.maximalIdeal R).toCotangent ⟨matrixInProof_65 j, hzmImpl j⟩ : IsLocalRing.CotangentSpace R))
    ((chartChartMembership.idealIffSubmodule spanInsert htm).1 hIdealEqIsLocalRing) ((chartChartMembership.idealIffSubmodule matrixInProof_65 hzmImpl).1 hspz)
  have hSBound_9 : Ideal.span (Set.range (spanInsert ∘ σ)) = IsLocalRing.maximalIdeal R :=
    (chartChartMembership.idealIffSubmodule (spanInsert ∘ σ) (fun j => htm (σ j))).2 hσ
  refine ⟨b, σ, hb, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hSBound_9 ▸ htm i)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples qs.asIdeal.primeCompl Finset.univ r
  choose a ha using fun j => RingHom.mem_rangeS.1 (hs j (Finset.mem_univ j))
  obtain ⟨S, hS⟩ := hsurj s
  choose Q hQ using fun j => hsurj (a j)
  refine ⟨S, Q, ?_, ?_⟩
  · intro h0
    apply s.2
    have := taylor S
    rw [hS, h0, map_zero, sub_zero] at this
    exact this
  · have hNormLeK : ∑ j, ((r j : R) : K) * ((spanInsert (σ j) : R) : K) = ((spanInsert i : R) : K) := by
      rw [← hr]; simp
    have haK : ∀ j, ((a j : X.chartImpl b) : K) = ((s : X.chartImpl b) : K) * ((r j : R) : K) := by
      intro j
      have := congrArg (fun x : R => (x : K)) (ha j)
      rw [Algebra.smul_def] at this
      exact this
    have h0 : ((s : X.chartImpl b) * t' i - ∑ j, a j * t' (σ j) : X.chartImpl b) = 0 := by
      apply Subtype.ext
      have e1 : ∀ k, ((t' k : X.chartImpl b) : K) = ((spanInsert k : R) : K) := fun k => rfl
      push_cast [e1, haK]
      rw [← hNormLeK, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun j _ => by ring
    rw [← hcoImpl]
    simp only [map_sub, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hS, hQ]
    exact congrArg Subtype.val h0

end Arithmetic.GeneralTypeModels
