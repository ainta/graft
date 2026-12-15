// Exercise public combinatorial word decoding on boundaries and sample values.
#define WALLET_AS_LIBRARY
#include "wallet.cpp"
using namespace trial;
int main(){
    try{
        unsigned id;std::string token;
        while(std::cin>>id>>token){
            bool found=false;
            for(auto& c:choices){
                if(unsigned(c.p.id)!=id)continue;
                auto h=exact<32>(unhex(token));Vec d;
                auto& table=ranked::table(c.p);table.unrank(c.p,h,d);
                std::cout<<id<<" "<<hex(d)<<" "<<table.tab.size()*sizeof(ranked::Count)<<"\n";
                found=true;break;
            }
            check(found,"profile");
        }
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
