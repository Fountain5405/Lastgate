//! Parameter checks, separate from timing. Exit code 1 if any check fails.
use ark_ec::{
    short_weierstrass::{Affine, SWCurveConfig},
    AffineRepr, CurveGroup,
};
use ark_ff::{BigInteger, Field, One, PrimeField, Zero};
use curve383_msm::*;

fn mr<F: PrimeField>() -> bool {
    let n = F::MODULUS;
    let mut d = n;
    d.sub_with_borrow(&1u64.into());
    let mut s = 0;
    while d.is_even() {
        d.div2();
        s += 1;
    }
    let minus_one = -F::one();
    'base: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] {
        let mut x = F::from(a).pow(d);
        if x.is_one() || x == minus_one {
            continue;
        }
        for _ in 1..s {
            x.square_in_place();
            if x == minus_one {
                continue 'base;
            }
        }
        return false;
    }
    true
}

fn rep(name: &str, check: &str, ok: bool, bad: &mut bool) {
    println!("PARAM curve={name} check={check} result={}", if ok { "PASS" } else { "FAIL" });
    *bad |= !ok;
}

fn run<C: SWCurveConfig>(name: &str, bad: &mut bool)
where
    C::BaseField: PrimeField,
    C::ScalarField: PrimeField,
{
    type B<C> = <C as ark_ec::CurveConfig>::BaseField;
    let g = C::GENERATOR;
    println!("PARAM curve={name} info=base_bits:{} scalar_bits:{}", B::<C>::MODULUS_BIT_SIZE, C::ScalarField::MODULUS_BIT_SIZE);
    rep(name, "base_field_modulus_probable_prime", mr::<B<C>>(), bad);
    rep(name, "scalar_field_modulus_probable_prime", mr::<C::ScalarField>(), bad);
    rep(name, "generator_on_curve", g.is_on_curve(), bad);
    rep(name, "generator_y_even", g.y.into_bigint().is_even(), bad);
    // smallest x with a point; even y; must equal the generator
    let mut x = B::<C>::zero();
    let found = loop {
        let rhs = x.square() * x + C::COEFF_A * x + C::COEFF_B;
        if let Some(mut y) = rhs.sqrt() {
            if !y.into_bigint().is_even() {
                y = -y;
            }
            break Affine::<C>::new_unchecked(x, y);
        }
        x += B::<C>::one();
    };
    rep(name, "generator_is_smallest_x_even_y", found == g, bad);
    let n = C::ScalarField::MODULUS;
    rep(name, "order_times_G_is_identity", g.mul_bigint(n).is_zero(), bad);
    let mut nm1 = n;
    nm1.sub_with_borrow(&1u64.into());
    rep(name, "order_minus_1_times_G_is_minus_G", g.mul_bigint(nm1).into_affine() == -g, bad);
}

fn main() {
    let mut bad = false;
    run::<Helios255>("helios255", &mut bad);
    run::<Selene255>("selene255", &mut bad);
    run::<Helios383>("helios383", &mut bad);
    run::<Selene383>("selene383", &mut bad);
    println!("PARAM overall={}", if bad { "FAIL" } else { "PASS" });
    std::process::exit(bad as i32);
}
