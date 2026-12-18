//! Four short Weierstrass curves y^2 = x^3 - 3x + b for the curve383-msm benchmark.
//! 255-bit parameters: monero-oxide 676a83a1cd, crypto/helioselene/src (see README.md for file:line).
//! 383-bit parameters: tevador gist as relayed in request.md (unchecked by us; see bin/params.rs).
use ark_ec::{
    models::CurveConfig,
    short_weierstrass::{Affine, SWCurveConfig},
};
use ark_ff::{fields::MontConfig, Fp256, Fp384, MontBackend, MontFp};

macro_rules! field {
    ($cfg:ident, $name:ident, $fp:ident, $limbs:literal, $modulus:literal, $nonres:literal) => {
        // `generator` is the smallest quadratic non-residue (enough for arkworks' sqrt); not a primitive root.
        #[derive(MontConfig)]
        #[modulus = $modulus]
        #[generator = $nonres]
        pub struct $cfg;
        pub type $name = $fp<MontBackend<$cfg, $limbs>>;
    };
}

// p383 = 2^383 - 187, q383 = 2^383 - 1808448902127852714856929094364657048653495778980745045745
field!(P383Cfg, P383, Fp384, 6, "19701003098197239606139520050071806902539869635232723333974146702122860885748605305707133127442457820403313995153221", "2");
field!(Q383Cfg, Q383, Fp384, 6, "19701003098197239606139520050071806902539869635232723333972338253220733033033748376612768470393804324624333250107663", "5");
// 2^255 - 19 (dalek FieldElement, helioselene lib.rs:23) and the helioselene field (field/mod.rs:25-26)
field!(P255Cfg, P255, Fp256, 4, "57896044618658097711785492504343953926634992332820282019728792003956564819949", "2");
field!(Q255Cfg, Q255, Fp256, 4, "57896044618658097711785492504343953926623305935230693509004809574567321395027", "2");

macro_rules! curve {
    ($cfg:ident, $base:ident, $scalar:ident, $b:literal, $gx:literal, $gy:literal) => {
        pub struct $cfg;
        impl CurveConfig for $cfg {
            type BaseField = $base;
            type ScalarField = $scalar;
            const COFACTOR: &'static [u64] = &[1];
            const COFACTOR_INV: $scalar = MontFp!("1");
        }
        impl SWCurveConfig for $cfg {
            type ZeroFlag = bool;
            const COEFF_A: $base = MontFp!("-3");
            const COEFF_B: $base = MontFp!($b);
            const GENERATOR: Affine<Self> = Affine::new_unchecked(MontFp!($gx), MontFp!($gy));
        }
    };
}

curve!(Helios383, P383, Q383,
    "7639288295809514097687283186162697497866061114373007597070033237731136686616989469672696985202035965371064560264587",
    "1",
    "9219993570598605963940414879701997506360610319180006971942603280051773030618377619254596143639626760199251948344214");
curve!(Selene383, Q383, P383,
    "7939598898764573883092720603167237231165909134421251333331805229347575110821546377864137543705280034751459447637776",
    "1",
    "9579052193408989620536044190543067836496346106681859092681360524796279277925868183223164494291400973087263863013102");
// helioselene point.rs:448-455 (Helios: b, G_Y), 486-493 (Selene), G_X = 1 at point.rs:29
curve!(Helios255, P255, Q255,
    "17523451383230374900436292617863907649717438939964238673872692863501483215968",
    "1",
    "43927350165885181914572701368652294970994947138804342515295004363921039321018");
curve!(Selene255, Q255, P255,
    "25675911719867737339625140396204798989996478324626569376465022644547366285284",
    "1",
    "25798700515841442074436724357845010259191889815205036617843407906692357567936");
