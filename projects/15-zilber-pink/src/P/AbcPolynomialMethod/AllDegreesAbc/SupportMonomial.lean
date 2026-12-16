import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition3

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 tendstoAtTop)

private theorem finsuppEqProd_4 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p) (hx : (x aevalIff_5).coeff 0 = 1) (b : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι Unit s => n)) (e : ℕ) :
    ((b + Finsupp.single (tendstoAtTop n hn) e).prod fun (i : elimInr (fun _ : ArithmeticCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : elimInr (fun _ : ArithmeticCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := tendstoAtTop n hn) (b := e) (pow_zero ((x aevalIff_5).coeff 0))
    (h := fun (i : elimInr (fun _ : ArithmeticCarrier ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem supportMonomial_20 : PrimeSubfieldCondition_21 := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (tendstoAtTop n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact finsuppEqProd_4 hn x hx a _

end Arithmetic.AllDegreesForm.WeightedHomogenization
