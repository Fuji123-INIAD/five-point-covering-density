import CoverFive.Geometry

namespace CoverFive.DualRelations

/-- Three signed linear congruences around a triangle imply a determinant
congruence at each of its vertices. This form also admits difference edges. -/
private theorem coordinate {d a b c p q r s u v : ℤ}
    (ab : d ∣ p*a+q*b) (bc : d ∣ r*b+s*c) (ca : d ∣ u*c+v*a) :
    d ∣ (p*r*u+q*s*v)*a := by
  obtain ⟨i,hi⟩ := ab
  obtain ⟨j,hj⟩ := bc
  obtain ⟨k,hk⟩ := ca
  refine ⟨r*u*i-q*u*j+q*s*k,?_⟩
  linear_combination (r*u)*hi-(q*u)*hj+(q*s)*hk

/-- On a primitive shape the modulus itself divides the signed determinant.
In particular a strictly positive determinant smaller than d rules out the
three proposed edge relations simultaneously. -/
theorem determinant_dvd {d a b c : ℕ} {p q r s u v : ℤ}
    (primitive : Nat.gcd (Nat.gcd (Nat.gcd a b) c) d = 1)
    (ab : (d:ℤ) ∣ p*a+q*b) (bc : (d:ℤ) ∣ r*b+s*c) (ca : (d:ℤ) ∣ u*c+v*a) :
    (d:ℤ) ∣ p*r*u+q*s*v := by
  let D := p*r*u+q*s*v
  have aD : (d:ℤ) ∣ D*a := coordinate ab bc ca
  have bD : (d:ℤ) ∣ D*b := by
    simpa only [D,mul_assoc,mul_comm,mul_left_comm] using coordinate bc ca ab
  have cD : (d:ℤ) ∣ D*c := by
    simpa only [D,mul_assoc,mul_comm,mul_left_comm] using coordinate ca ab bc
  obtain ⟨i,hi⟩ := aD
  obtain ⟨j,hj⟩ := bD
  obtain ⟨k,hk⟩ := cD
  obtain ⟨z,w,hw⟩ := Geometry.primitive_of_gcd primitive
  change z 0*(a:ℤ)+z 1*(b:ℤ)+z 2*(c:ℤ)+w*(d:ℤ)=1 at hw
  change (d:ℤ) ∣ D
  refine ⟨z 0*i+z 1*j+z 2*k+w*D,?_⟩
  linear_combination -D*hw+(z 0)*hi+(z 1)*hj+(z 2)*hk

#print axioms determinant_dvd

end CoverFive.DualRelations
