use verus_fourier::domain::binary::*;
use verus_fourier::domain::numeric::*;

const EPS: f64 = 1e-10;

#[test]
fn test_binary_roundtrips_and_bitrev() {
    for k in 0..64 {
        let (q, r) = decomp(k);
        assert_eq!(recomp(q, r), k);
    }
    assert_eq!(bits(4, 13), vec![1, 0, 1, 1]);
    assert_eq!(bitrev(4, 13), 11);
    assert_eq!(bitrev(4, 11), 13);
    for k in 0..16 {
        assert_eq!(of_bits(&bits(4, k)), k);
        assert_eq!(bitrev(4, bitrev(4, k)), k);
        assert!(bitrev(4, k) < 16);
    }
    assert_eq!(
        peel_choices(4, 13),
        vec![
            HalfChoice::Right,
            HalfChoice::Left,
            HalfChoice::Right,
            HalfChoice::Right
        ]
    );
    for k in 0..32 {
        assert_eq!(rebuild_from_choices(&peel_choices(4, k)), k % 16);
    }
}

#[test]
fn test_fft_concentrates_basis_at_bitrev() {
    let n = 4;
    for k in 0..16 {
        let out = fft(n, 0.5, &basis_f(n, k));
        let target = bitrev(n, k);
        for (j, &val) in out.iter().enumerate() {
            let expected = if j == target { C64::ONE } else { C64::ZERO };
            assert!(val.dist(expected) < EPS, "k={k}, j={j}, got={val:?}");
        }
    }
}

#[test]
fn test_ifft_fft_roundtrip() {
    let n = 4;
    let x: Vec<C64> = (0..16)
        .map(|j| C64::new((j as f64 * 0.7).sin(), (j as f64 * 1.3).cos()))
        .collect();
    let recov = ifft(n, 1.0, &fft(n, 0.5, &x));
    for (a, b) in recov.iter().zip(x.iter()) {
        assert!(a.dist(*b) < EPS);
    }
}

#[test]
fn test_qfft_norm_preservation_and_unit_basis() {
    let n = 4;
    let x: Vec<C64> = (0..16)
        .map(|j| C64::new((j + 1) as f64 * 0.25, -(((j * 3) % 7) as f64) * 0.4))
        .collect();
    assert!((sq_norm(&qfft(n, &x)) - sq_norm(&x)).abs() < EPS);
    for k in 0..16 {
        assert!((sq_norm(&basis_fhat(n, k)) - 1.0).abs() < EPS);
    }
}

#[test]
fn test_dsinc_kronecker_and_product_formula() {
    let n = 4;
    for k in 0..16 {
        for m in 0..16 {
            let expected = if m == k { C64::ONE } else { C64::ZERO };
            assert!(dsinc(n, k as f64, m).dist(expected) < EPS);
        }
    }
    let kappa = 5.37;
    for k in 0..16 {
        assert!(dsinc(n, kappa, k).dist(dsinc_prod(n, kappa, k)) < EPS);
    }
}

#[test]
fn test_dft_inner_bridge() {
    let n = 4;
    let c: f64 = 0.5;
    let scale = (1.0 / c).powi(n as i32);
    let x: Vec<C64> = (0..16)
        .map(|j| {
            C64::new(
                (((j * 5 + 2) % 11) as f64) * 0.3,
                (((j * 7 + 1) % 13) as f64) * 0.2,
            )
        })
        .collect();
    let y = fft(n, c, &x);
    for m in 0..16 {
        let lhs = dft_inner(n, m, &x);
        let rhs = y[bitrev(n, m)].scale(scale);
        assert!(lhs.dist(rhs) < EPS);
    }
}

#[test]
fn test_butterfly_real_stage_splits_frequency_and_scales_amplitude() {
    use std::f64::consts::{FRAC_1_SQRT_2, PI};
    let n = 3; // length 16 -> two length-8 signals
    for &(v, c) in &[(13.3_f64, 0.5_f64), (5.37, 0.5), (13.3, FRAC_1_SQRT_2)] {
        let (out_l, out_r) = butterfly_stage(n, c, &basis_f_real(n + 1, v));
        let phase = cis(PI * v / 2.0);
        let coeff_l = phase.scale(2.0 * c * (PI * v / 2.0).cos());
        let coeff_r = (-C64::I) * phase.scale(2.0 * c * (PI * v / 2.0).sin());
        let f_even = basis_f_real(n, v / 2.0);
        let f_odd = basis_f_real(n, (v - 1.0) / 2.0);
        for j in 0..8 {
            assert!(out_l[j].dist(coeff_l * f_even[j]) < EPS);
            assert!(out_r[j].dist(coeff_r * f_odd[j]) < EPS);
        }
        // Energy conservation of the two branch amplitude scalars: |coeff_l|^2 + |coeff_r|^2 = (2c)^2
        assert!(((coeff_l.norm_sq() + coeff_r.norm_sq()) - (2.0 * c).powi(2)).abs() < EPS);
    }
}
