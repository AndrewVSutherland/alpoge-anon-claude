import P.ArithmeticMiyaokaYau.FinitePlaceHeights.FinitePlaceInf

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

namespace ArithmeticCondition_208

open IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def finitePlaceEqFinrank (w : FinitePlace E) : FinitePlace F :=
  FinitePlace.mk (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal)

def eeInProof (w : FinitePlace E) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)

lemma normLeExp_17 (w : FinitePlace E) : 0 < eeInProof (F := F) w :=
  mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 F))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 F))

lemma algebraMapEqMaximalIdeal (w : FinitePlace E) (a : F) :
    w (algebraMap F E a) = finitePlaceEqFinrank w a ^ eeInProof (F := F) w := by
  have : w.maximalIdeal.asIdeal.LiesOver
      (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal).asIdeal := ⟨rfl⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
    (HeightOneSpectrum.under (𝓞 F) w.maximalIdeal) w.maximalIdeal a
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding_eq] at h
  rw [h]
  rfl

def heightOneSpectrum_27 (l : FinitePlace F) (q : l.maximalIdeal.asIdeal.primesOver (𝓞 E)) :
    HeightOneSpectrum (𝓞 E) :=
  ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver l.maximalIdeal.ne_bot q.2⟩

def aevalEqZero_3 (l : FinitePlace F) : Finset (FinitePlace E) :=
  Finset.univ.image fun q => FinitePlace.mk (heightOneSpectrum_27 (E := E) l q)

lemma maximalIdealIff_2 (l : FinitePlace F) (w : FinitePlace E) :
    w ∈ aevalEqZero_3 l ↔ finitePlaceEqFinrank w = l := by
  constructor
  · intro hw
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hw
    have h2 := q.2.2
    unfold finitePlaceEqFinrank
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk]
    ext1
    exact (Ideal.over_def q.1 l.maximalIdeal.asIdeal).symm
  · intro hw
    have h1 : w.maximalIdeal.asIdeal.under (𝓞 F) = l.maximalIdeal.asIdeal := by
      rw [← hw]
      unfold finitePlaceEqFinrank
      rw [FinitePlace.maximalIdeal_mk]
      rfl
    refine Finset.mem_image.mpr ⟨⟨w.maximalIdeal.asIdeal, w.maximalIdeal.isPrime, ⟨h1.symm⟩⟩,
      Finset.mem_univ _, ?_⟩
    apply FinitePlace.maximalIdeal_injective
    dsimp only
    rw [FinitePlace.maximalIdeal_mk]
    rfl

lemma finLeFinrank (l : FinitePlace F) :
    ∑ w ∈ aevalEqZero_3 (E := E) l, eeInProof (F := F) w = finrank F E := by
  unfold aevalEqZero_3
  rw [Finset.sum_image]
  · have key := Ideal.sum_ramification_inertia_eq_finrank l.maximalIdeal.asIdeal (𝓞 E)
    rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E] at key
    rw [← key]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold eeInProof
    rw [FinitePlace.maximalIdeal_mk]
    rfl
  · intro q _ q' _ h
    rw [FinitePlace.mk_eq_iff] at h
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

end ArithmeticCondition_208

theorem arithmeticCondition_41 : ArithmeticCondition_208 := by
  intro F E _ _ _ _ _
  exact ⟨ArithmeticCondition_208.finitePlaceEqFinrank, ArithmeticCondition_208.eeInProof, ArithmeticCondition_208.normLeExp_17, ArithmeticCondition_208.algebraMapEqMaximalIdeal,
    fun l => ⟨ArithmeticCondition_208.aevalEqZero_3 l, ArithmeticCondition_208.maximalIdealIff_2 l, ArithmeticCondition_208.finLeFinrank l⟩⟩

end Arithmetic.Parshin.PluricanonicalDegree
