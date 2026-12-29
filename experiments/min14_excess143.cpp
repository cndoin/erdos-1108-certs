// The excess S/rad(S)^2 equals 1064448 times the excess of Y.
#define main balance_main
#include "min14_balance143_check.cpp"
#undef main

int main(){
    std::cout<<"scale,lower_exclusive,upper_inclusive,rows,through89,through139,through599\n";
    return sweep(mpz_class("172663734621046669201407521582251933"),unit,1064448);
}
